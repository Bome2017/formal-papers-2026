module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18271.Recurrence
public import Papers.arxiv_2609_18271.QuarterRange
public import PaperLib.NumberTheory.MultipleZeta.KanekoZagierRing
public import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
import Papers.arxiv_2609_18271.DoubleSumAndWronskian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversing the Recurrence, Endpoint Congruences Modulo $p^2$, and Tasaka's Conjecture

Formalization of Section 3.3 (`lem:collapse`, `eq:freeze`, `eq:G-hat`, `lem:reflection`,
`eq:hat-solution`), endpoint congruences modulo $p^2$ (`eq:strong-main`), and Tasaka's conjecture
in $\mathcal{A}$ from Henrik Bachmann, *A $q$-recurrence for a finite Apéry limit*
(`arXiv:2609.18271`), under standard Lean axioms.

## Main declarations

- `recCoeffA_zmod_eq_zero_iff`, `recCoeffA_zmod_ne_zero_of_gt_mirror`, `recCoeffA_sub_zmod`,
  `recCoeffP_sub_one_sub_zmod`: zeros and symmetry of `recCoeffA` and `recCoeffP` modulo `p`.
- `quarterLambda`, `zmod_eq_zero_of_quarter_eq_zero`, `seqC_eq_quarterLambda_mul_seqA_zmod`,
  `seqA_zmod_eq_zero_of_mirror_le`, `seqC_zmod_eq_zero_of_mirror_le`: forward freezing and
  backward collapse modulo `p`.
- `revScaleG`, `revSeq`, `isPIntegral_revSeq`, `revSeq_reflection`: reversed recurrence scaling
  and reflection formula $\widehat{u}_k \equiv (u_{p-1}/p) A_k - (p^3 u_p) C_k \pmod{p}$.
- `seqA_pred_mod_prime_sq`, `seqC_pred_mod_prime_sq`, `isPIntegral_seqC_pred_div_seqA_pred`,
  `seqC_pred_div_seqA_pred_zmod`: endpoint congruences modulo $p^2$ and ratio modulo $p$.
- `aperyEndpointRatioKZ`, `tasaka_conjecture`: unconditional proof of Tasaka's conjecture
  $(C_{p-1} / A_{p-1})_p = \frac{2}{21} Z(3)$ in `MultipleZeta.KanekoZagierRing`.

## Source correspondence

- Sec. 3.3 roots and symmetry: `recCoeffA_zmod_eq_zero_iff`,
  `recCoeffA_zmod_ne_zero_of_gt_mirror`, `recCoeffA_sub_zmod`, `recCoeffP_sub_one_sub_zmod`.
- `lem:collapse`, `eq:freeze`: `quarterLambda`, `seqC_eq_quarterLambda_mul_seqA_zmod`,
  `seqA_zmod_eq_zero_of_mirror_le`, `seqC_zmod_eq_zero_of_mirror_le`.
- `eq:G-hat`, `lem:reflection`, `eq:hat-solution`: `revScaleG`, `revSeq`, `isPIntegral_revSeq`,
  `revSeq_reflection`.
- `eq:strong-main` & ratio: `seqA_pred_mod_prime_sq`, `seqC_pred_mod_prime_sq`,
  `isPIntegral_seqC_pred_div_seqA_pred`, `seqC_pred_div_seqA_pred_zmod`.
- Sec. 1 & Sec. 3.3 Tasaka's conjecture: `aperyEndpointRatioKZ`, `tasaka_conjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

/-! ### Auxiliary `ZMod p` and coefficient lemmas -/

section
variable {p : ℕ} [Fact p.Prime]

private lemma zmod_natCast_ne_zero {n : ℕ} (h0 : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt h0 hlt)

private lemma not_dvd_pow_four {n : ℕ} (h0 : 0 < n) (hlt : n < p) : ¬ p ∣ n ^ 4 :=
  fun hd ↦ Nat.not_dvd_of_pos_of_lt h0 hlt ((Fact.out : p.Prime).dvd_of_dvd_pow hd)

private lemma zmod_pow_four_ne_zero {n : ℕ} (h0 : 0 < n) (hlt : n < p) :
    (((n : ℚ) ^ 4 : ℚ) : ZMod p) ≠ 0 := by
  rw [ratCast_zmod_pow (isPIntegral_natCast n) 4, Rat.cast_natCast]
  exact pow_ne_zero 4 (zmod_natCast_ne_zero h0 hlt)

private lemma zmod_add_one_pow_four_ne_zero {n : ℕ} (hn : n + 1 < p) :
    ((n : ZMod p) + 1) ^ 4 ≠ 0 := by
  refine pow_ne_zero 4 ?_
  have h := zmod_natCast_ne_zero (p := p) (n := n + 1) (by omega) hn
  rwa [Nat.cast_add, Nat.cast_one] at h

private lemma zmod_three_ne_zero (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (p := p) (n := 3) (by omega) (by omega)

private lemma zmod_21_ne_zero (hp : 11 ≤ p) : (21 : ZMod p) ≠ 0 := by
  rw [show (21 : ZMod p) = ((3 : ℕ) : ZMod p) * ((7 : ℕ) : ZMod p) by norm_num]
  exact mul_ne_zero (zmod_three_ne_zero (by omega)) (zmod_natCast_ne_zero (by omega) (by omega))

private lemma zmod_63_ne_zero (hp : 11 ≤ p) : (63 : ZMod p) ≠ 0 := by
  rw [show (63 : ZMod p) = ((7 : ℕ) : ZMod p) * ((9 : ℕ) : ZMod p) by norm_num]
  exact mul_ne_zero (zmod_natCast_ne_zero (by omega) (by omega))
    (zmod_natCast_ne_zero (by omega) (by omega))

private lemma recCoeffA_eq_intCast (n : ℕ) :
    recCoeffA n = ((4 * (n : ℤ) ^ 2 * (16 * (n : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
  rw [recCoeffA_def]; push_cast; ring

private lemma recCoeffP_eq_intCast (n : ℕ) : recCoeffP n =
    ((65 * (n : ℤ) ^ 4 + 130 * (n : ℤ) ^ 3 + 105 * (n : ℤ) ^ 2 + 40 * (n : ℤ) + 6 : ℤ) : ℚ) := by
  rw [recCoeffP_def]; push_cast; ring

private lemma isPIntegral_recCoeffA (n : ℕ) : IsPIntegral p (recCoeffA n) := by
  rw [recCoeffA_eq_intCast]; exact isPIntegral_intCast _

private lemma isPIntegral_recCoeffP (n : ℕ) : IsPIntegral p (recCoeffP n) := by
  rw [recCoeffP_eq_intCast]; exact isPIntegral_intCast _

private lemma recCoeffA_zmod_eq (n : ℕ) : (recCoeffA n : ZMod p) =
    4 * (n : ZMod p) ^ 2 * (4 * (n : ZMod p) - 1) * (4 * (n : ZMod p) + 1) := by
  rw [recCoeffA_eq_intCast, Rat.cast_intCast]; push_cast; ring

private lemma recCoeffP_zmod_eq (n : ℕ) : (recCoeffP n : ZMod p) = 65 * (n : ZMod p) ^ 4 +
    130 * (n : ZMod p) ^ 3 + 105 * (n : ZMod p) ^ 2 + 40 * (n : ZMod p) + 6 := by
  rw [recCoeffP_eq_intCast, Rat.cast_intCast]; push_cast; ring

private lemma aperyRecurrence_zmod {u : ℕ → ℚ} (hu : IsAperyRecurrence u)
    (hint : ∀ n ≤ p - 1, IsPIntegral p (u n)) {n : ℕ} (hn1 : 1 ≤ n) (hnp : n + 1 ≤ p - 1) :
    (recCoeffA n : ZMod p) * (u (n - 1) : ZMod p) - (recCoeffP n : ZMod p) * (u n : ZMod p) +
      ((n : ZMod p) + 1) ^ 4 * (u (n + 1) : ZMod p) = 0 := by
  have hrec := congrArg (Rat.cast (K := ZMod p)) (hu.apply n hn1)
  have hA := isPIntegral_mul (isPIntegral_recCoeffA (p := p) n) (hint (n - 1) (by omega))
  have hP := isPIntegral_mul (isPIntegral_recCoeffP (p := p) n) (hint n (by omega))
  have hN := isPIntegral_pow (isPIntegral_add (isPIntegral_natCast (p := p) n) isPIntegral_one) 4
  rw [Rat.cast_zero, ratCast_zmod_add (isPIntegral_sub hA hP) (isPIntegral_mul hN (hint _ hnp)),
    ratCast_zmod_sub hA hP, ratCast_zmod_mul (isPIntegral_recCoeffA n) (hint (n - 1) (by omega)),
    ratCast_zmod_mul (isPIntegral_recCoeffP n) (hint n (by omega)),
    ratCast_zmod_mul hN (hint (n + 1) hnp),
    ratCast_zmod_pow (isPIntegral_add (isPIntegral_natCast n) isPIntegral_one) 4,
    ratCast_zmod_add (isPIntegral_natCast n) isPIntegral_one, Rat.cast_natCast, Rat.cast_one]
    at hrec
  exact hrec

end

private lemma nat_eq_of_zmod_eq {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-! ### Zeros and symmetry of recurrence coefficients modulo $p$ -/

/-- For prime $p \ge 11$ and $1 \le n \le p - 1$, $a_n \equiv 0 \pmod{p}$ iff $n = r$ or
$n = p - r$. -/
theorem recCoeffA_zmod_eq_zero_iff {p n : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hn1 : 1 ≤ n) (hnp : n ≤ p - 1) :
    (recCoeffA n : ZMod p) = 0 ↔ n = quarterIndex p ∨ n = mirrorIndex p := by
  constructor
  · intro h0; rw [recCoeffA_zmod_eq] at h0
    have h4 : (4 : ZMod p) ≠ 0 := by
      simpa using zmod_natCast_ne_zero (p := p) (n := 4) (by omega) (by omega)
    have hfac : (4 * (n : ZMod p) - 1) * (4 * (n : ZMod p) + 1) = 0 :=
      (mul_eq_zero.mp (by linear_combination h0)).resolve_left
        (mul_ne_zero h4 (pow_ne_zero 2 (zmod_natCast_ne_zero (by omega) (by omega))))
    set r := quarterIndex p with hr_def; set s := mirrorIndex p with hs_def
    have hr3 := three_le_quarterIndex hp; have h2r := two_mul_quarterIndex_lt hp
    have hrlt : r < p := by omega
    have hslt : s < p := by rw [hs_def, mirrorIndex_def]; omega
    have hscast : (s : ZMod p) = -(r : ZMod p) := by
      rw [hs_def, mirrorIndex_def, Nat.cast_sub (by omega : r ≤ p), ZMod.natCast_self, zero_sub]
    have h4rs : (4 * (r : ZMod p) = -1 ∧ 4 * (s : ZMod p) = 1) ∨
        (4 * (r : ZMod p) = 1 ∧ 4 * (s : ZMod p) = -1) := by
      rcases prime_four_cases (p := p) (by omega) with ⟨h1, _⟩ | ⟨h3, _⟩
      · have h4r : 4 * (r : ZMod p) = -1 := by
          have hz : ((4 * r + 1 : ℕ) : ZMod p) = 0 := by rw [← h1, ZMod.natCast_self]
          push_cast at hz; linear_combination hz
        exact Or.inl ⟨h4r, by rw [hscast]; linear_combination -h4r⟩
      · have h4r : 4 * (r : ZMod p) = 1 := by
          have hz : ((4 * r - 1 : ℕ) : ZMod p) = 0 := by rw [← h3, ZMod.natCast_self]
          rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)] at hz; push_cast at hz; linear_combination hz
        exact Or.inr ⟨h4r, by rw [hscast]; linear_combination -h4r⟩
    have hsolve : ∀ m < p, 4 * (n : ZMod p) = 4 * (m : ZMod p) → n = m := fun m hm heq ↦
      nat_eq_of_zmod_eq (by omega) hm (mul_left_cancel₀ h4 heq)
    rcases h4rs with ⟨h4r, h4s⟩ | ⟨h4r, h4s⟩ <;> rcases mul_eq_zero.mp hfac with hm | hp'
    · exact Or.inr (hsolve s hslt (by linear_combination hm - h4s))
    · exact Or.inl (hsolve r hrlt (by linear_combination hp' - h4r))
    · exact Or.inl (hsolve r hrlt (by linear_combination hm - h4r))
    · exact Or.inr (hsolve s hslt (by linear_combination hp' - h4s))
  · rintro (rfl | rfl)
    exacts [recCoeffA_quarter_zmod (by omega), recCoeffA_mirror_zmod (by omega)]

/-- For prime $p \ge 11$ and $p - r < n \le p - 1$, $a_n \not\equiv 0 \pmod{p}$. -/
theorem recCoeffA_zmod_ne_zero_of_gt_mirror {p n : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hsn : mirrorIndex p < n) (hnp : n ≤ p - 1) : (recCoeffA n : ZMod p) ≠ 0 := by
  have hrs := quarterIndex_lt_mirrorIndex hp; have hr3 := three_le_quarterIndex hp
  rw [Ne, recCoeffA_zmod_eq_zero_iff hp (by omega) hnp]; omega

/-- Symmetry $a_{p - k} \equiv a_k \pmod{p}$ for $k \le p$. -/
theorem recCoeffA_sub_zmod {p k : ℕ} [Fact p.Prime] (hk : k ≤ p) :
    (recCoeffA (p - k) : ZMod p) = (recCoeffA k : ZMod p) := by
  rw [recCoeffA_zmod_eq, recCoeffA_zmod_eq, Nat.cast_sub hk, ZMod.natCast_self, zero_sub]; ring

/-- Symmetry $P(p - 1 - k) \equiv P(k) \pmod{p}$ for $k \le p - 1$. -/
theorem recCoeffP_sub_one_sub_zmod {p k : ℕ} [Fact p.Prime] (hk : k ≤ p - 1) :
    (recCoeffP (p - 1 - k) : ZMod p) = (recCoeffP k : ZMod p) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hcast : ((p - 1 - k : ℕ) : ZMod p) = -1 - (k : ZMod p) := by
    rw [show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self]
    push_cast; ring
  rw [recCoeffP_zmod_eq, recCoeffP_zmod_eq, hcast]; ring

/-! ### Forward freezing and backward collapse (`lem:collapse`, `eq:freeze`) -/

/-- Quarter-range proportionality constant $\lambda = C_r / A_r$. -/
def quarterLambda (p : ℕ) : ℚ := seqC (quarterIndex p) / seqA (quarterIndex p)

/-- Definitional equation for `quarterLambda`. -/
theorem quarterLambda_def (p : ℕ) :
    quarterLambda p = seqC (quarterIndex p) / seqA (quarterIndex p) := by rfl

/-- `quarterLambda p` is `p`-integral for every prime $p \ge 11$. -/
theorem isPIntegral_quarterLambda {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    IsPIntegral p (quarterLambda p) := by rw [quarterLambda_def]; exact (quarter_lambda_zmod hp).1

/-- Modulo $p$, $\lambda \equiv \frac{1}{21} B_{p-3} \pmod{p}$ for every prime $p \ge 11$. -/
theorem quarterLambda_zmod {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    (quarterLambda p : ZMod p) = (21 : ZMod p)⁻¹ * (bernoulli (p - 3) : ZMod p) := by
  rw [quarterLambda_def]; exact (quarter_lambda_zmod hp).2

/-- Any $p$-integral solution $u$ of the Apéry recurrence vanishing modulo $p$ at $r$ vanishes
modulo $p$ on the entire range $r \le n \le p - 1$. -/
theorem zmod_eq_zero_of_quarter_eq_zero {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ} (hp : 11 ≤ p)
    (hu : IsAperyRecurrence u) (hint : ∀ n ≤ p - 1, IsPIntegral p (u n))
    (hr : (u (quarterIndex p) : ZMod p) = 0) :
    ∀ n, quarterIndex p ≤ n → n ≤ p - 1 → (u n : ZMod p) = 0 := by
  set r := quarterIndex p with hr_def
  have hr3 := three_le_quarterIndex hp; have h2r := two_mul_quarterIndex_lt hp
  have hshift : ∀ k, r + k ≤ p - 1 → (u (r + k) : ZMod p) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => simpa using hr
      | 1 =>
        have hrec := aperyRecurrence_zmod hu hint (n := r) (by omega) (by omega)
        rw [hr_def, recCoeffA_quarter_zmod (by omega), zero_mul, ← hr_def, hr, mul_zero, sub_self,
          zero_add] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left (zmod_add_one_pow_four_ne_zero (by omega))
      | m + 2 =>
        have hrec := aperyRecurrence_zmod hu hint (n := r + (m + 1)) (by omega) (by omega)
        rw [show r + (m + 1) - 1 = r + m by omega, show r + (m + 1) + 1 = r + (m + 2) by omega,
          ih m (by omega) (by omega), ih (m + 1) (by omega) (by omega),
          mul_zero, mul_zero, sub_self, zero_add] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left (zmod_add_one_pow_four_ne_zero (by omega))
  intro n hnr hnp; have := hshift (n - r) (by omega); rwa [Nat.add_sub_of_le hnr] at this

/-- Freezing congruence $C_n \equiv \lambda A_n \pmod{p}$ for $r \le n \le p - 1$
(`eq:freeze`). -/
theorem seqC_eq_quarterLambda_mul_seqA_zmod {p n : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hr : quarterIndex p ≤ n) (hn : n ≤ p - 1) :
    (seqC n : ZMod p) = (quarterLambda p : ZMod p) * (seqA n : ZMod p) := by
  let u : ℕ → ℚ := fun k ↦ seqC k - quarterLambda p * seqA k
  have hu : IsAperyRecurrence u := isAperyRecurrence_iff.mpr fun k hk ↦ by
    dsimp only [u]
    linear_combination isAperyRecurrence_seqC.apply k hk -
      quarterLambda p * isAperyRecurrence_seqA.apply k hk
  have hint : ∀ k ≤ p - 1, IsPIntegral p (u k) := fun k hk ↦
    isPIntegral_sub (isPIntegral_seqC hp hk)
      (isPIntegral_mul (isPIntegral_quarterLambda hp) (isPIntegral_seqA hp hk))
  have hrlt : quarterIndex p ≤ p - 1 := by have := two_mul_quarterIndex_lt hp; omega
  have hur : (u (quarterIndex p) : ZMod p) = 0 := by
    dsimp only [u]
    rw [ratCast_zmod_sub (isPIntegral_seqC hp hrlt)
        (isPIntegral_mul (isPIntegral_quarterLambda hp) (isPIntegral_seqA hp hrlt)),
      ratCast_zmod_mul (isPIntegral_quarterLambda hp) (isPIntegral_seqA hp hrlt),
      quarterLambda_def, ratCast_zmod_div (isPIntegral_seqC hp hrlt) (isPIntegral_seqA hp hrlt)
        (seqA_quarter_zmod_ne_zero hp),
      div_mul_cancel₀ _ (seqA_quarter_zmod_ne_zero hp), sub_self]
  have hun := zmod_eq_zero_of_quarter_eq_zero hp hu hint hur n hr hn
  dsimp only [u] at hun
  rw [ratCast_zmod_sub (isPIntegral_seqC hp hn)
      (isPIntegral_mul (isPIntegral_quarterLambda hp) (isPIntegral_seqA hp hn)),
    ratCast_zmod_mul (isPIntegral_quarterLambda hp) (isPIntegral_seqA hp hn)] at hun
  linear_combination hun

/-- Backward collapse: $A_n \equiv 0 \pmod{p}$ for $p - r \le n \le p - 1$ (`lem:collapse`). -/
theorem seqA_zmod_eq_zero_of_mirror_le {p n : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hs : mirrorIndex p ≤ n) (hn : n ≤ p - 1) : (seqA n : ZMod p) = 0 := by
  have hp1 : (seqA (p - 1) : ZMod p) = 0 := by
    rw [seqA_eq_aperyDoubleSum, Rat.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact prime_dvd_aperyDoubleSum_pred (by omega)
  have hback : ∀ k, k ≤ p - 1 - mirrorIndex p → (seqA (p - 1 - k) : ZMod p) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => simpa using hp1
      | 1 =>
        rw [show p - 1 - 1 = p - 2 by omega]
        have hrec := congrArg (Rat.cast (K := ZMod p))
          (isAperyRecurrence_seqA.apply (p - 1) (by omega))
        rw [show p - 1 - 1 = p - 2 by omega, show p - 1 + 1 = p by omega,
          show (((p - 1 : ℕ) : ℚ) + 1) ^ 4 = (p : ℚ) ^ 4 by
            congr 1; exact_mod_cast (show p - 1 + 1 = p by omega)] at hrec
        have hAp2 := isPIntegral_seqA hp (n := p - 2) (by omega)
        have hAp1 := isPIntegral_seqA hp (n := p - 1) le_rfl
        have hAp : IsPIntegral p (seqA p) := by
          rw [seqA_eq_aperyDoubleSum]; exact isPIntegral_natCast _
        have hA := isPIntegral_mul (isPIntegral_recCoeffA (p := p) (p - 1)) hAp2
        have hP := isPIntegral_mul (isPIntegral_recCoeffP (p := p) (p - 1)) hAp1
        have hLast := isPIntegral_mul (isPIntegral_pow (isPIntegral_natCast p) 4) hAp
        rw [Rat.cast_zero, ratCast_zmod_add (isPIntegral_sub hA hP) hLast, ratCast_zmod_sub hA hP,
          ratCast_zmod_mul (isPIntegral_recCoeffA _) hAp2,
          ratCast_zmod_mul (isPIntegral_recCoeffP _) hAp1,
          ratCast_zmod_mul (isPIntegral_pow (isPIntegral_natCast p) 4) hAp,
          ratCast_zmod_pow (isPIntegral_natCast p) 4, Rat.cast_natCast, ZMod.natCast_self,
          zero_pow (by norm_num), zero_mul, add_zero, hp1, mul_zero, sub_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left (recCoeffA_zmod_ne_zero_of_gt_mirror hp
          (lt_of_le_of_lt (mirrorIndex_le_sub_two hp) (by omega)) le_rfl)
      | m + 2 =>
        have hms := mirrorIndex_le_sub_two hp; have hr3 := three_le_quarterIndex hp
        have hrs := quarterIndex_lt_mirrorIndex hp
        have hrec := aperyRecurrence_zmod isAperyRecurrence_seqA
          (fun _ hj ↦ isPIntegral_seqA hp hj) (n := p - 1 - (m + 1)) (by omega) (by omega)
        rw [show p - 1 - (m + 1) - 1 = p - 1 - (m + 2) by omega,
          show p - 1 - (m + 1) + 1 = p - 1 - m by omega, ih (m + 1) (by omega) (by omega),
          ih m (by omega) (by omega), mul_zero, mul_zero, sub_zero, add_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left
          (recCoeffA_zmod_ne_zero_of_gt_mirror hp (n := p - 1 - (m + 1)) (by omega) (by omega))
  have := hback (p - 1 - n) (by omega); rwa [show p - 1 - (p - 1 - n) = n by omega] at this

/-- Backward collapse: $C_n \equiv 0 \pmod{p}$ for $p - r \le n \le p - 1$ (`lem:collapse`). -/
theorem seqC_zmod_eq_zero_of_mirror_le {p n : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hs : mirrorIndex p ≤ n) (hn : n ≤ p - 1) : (seqC n : ZMod p) = 0 := by
  have hrs := quarterIndex_lt_mirrorIndex hp
  rw [seqC_eq_quarterLambda_mul_seqA_zmod hp (by omega) hn,
    seqA_zmod_eq_zero_of_mirror_le hp hs hn, mul_zero]

/-! ### $p$-integrality of $u_{p-1} / p$ and $p^3 u_p$ -/

private lemma prime_cube_mul_eq_of_isAperyRecurrence {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ}
    (hu : IsAperyRecurrence u) (hp2 : 2 ≤ p) :
    (p : ℚ) ^ 3 * u p =
      recCoeffP (p - 1) * (u (p - 1) / (p : ℚ)) - recCoeffA (p - 1) * (u (p - 2) / (p : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hrec := hu.apply (p - 1) (by omega)
  have hpow : (((p - 1 : ℕ) : ℚ) + 1) ^ 4 = (p : ℚ) ^ 4 := by
    congr 1; exact_mod_cast (show p - 1 + 1 = p by omega)
  rw [show p - 1 - 1 = p - 2 by omega, show p - 1 + 1 = p by omega, hpow] at hrec
  field_simp; linear_combination hrec

section
variable {p : ℕ} [Fact p.Prime]

private lemma isPIntegral_prime_cube_mul_of_collapse {u : ℕ → ℚ} (hp : 11 ≤ p)
    (hu : IsAperyRecurrence u) (hint : ∀ n ≤ p - 1, IsPIntegral p (u n))
    (hzero : ∀ n, mirrorIndex p ≤ n → n ≤ p - 1 → (u n : ZMod p) = 0) :
    IsPIntegral p ((p : ℚ) ^ 3 * u p) := by
  have hms := mirrorIndex_le_sub_two hp
  have hu1 :=
    (isPIntegral_div_prime_iff (hint (p - 1) le_rfl)).mpr (hzero (p - 1) (by omega) le_rfl)
  have hu2 :=
    (isPIntegral_div_prime_iff (hint (p - 2) (by omega))).mpr (hzero (p - 2) hms (by omega))
  rw [prime_cube_mul_eq_of_isAperyRecurrence (p := p) hu (by omega)]
  exact isPIntegral_sub (isPIntegral_mul (isPIntegral_recCoeffP _) hu1)
    (isPIntegral_mul (isPIntegral_recCoeffA _) hu2)

/-- $A_{p-1} / p$ is $p$-integral for every prime $p \ge 11$. -/
theorem isPIntegral_seqA_pred_div_prime (hp : 11 ≤ p) :
    IsPIntegral p (seqA (p - 1) / (p : ℚ)) :=
  (isPIntegral_div_prime_iff (isPIntegral_seqA hp le_rfl)).mpr
    (seqA_zmod_eq_zero_of_mirror_le hp (by have := mirrorIndex_le_sub_two hp; omega) le_rfl)

/-- $C_{p-1} / p$ is $p$-integral for every prime $p \ge 11$. -/
theorem isPIntegral_seqC_pred_div_prime (hp : 11 ≤ p) :
    IsPIntegral p (seqC (p - 1) / (p : ℚ)) :=
  (isPIntegral_div_prime_iff (isPIntegral_seqC hp le_rfl)).mpr
    (seqC_zmod_eq_zero_of_mirror_le hp (by have := mirrorIndex_le_sub_two hp; omega) le_rfl)

/-- $p^3 A_p$ is $p$-integral for every prime $p \ge 11$. -/
theorem isPIntegral_prime_cube_mul_seqA (hp : 11 ≤ p) : IsPIntegral p ((p : ℚ) ^ 3 * seqA p) :=
  isPIntegral_prime_cube_mul_of_collapse hp isAperyRecurrence_seqA
    (fun _ hn ↦ isPIntegral_seqA hp hn) (fun _ hs hn ↦ seqA_zmod_eq_zero_of_mirror_le hp hs hn)

/-- $p^3 C_p$ is $p$-integral for every prime $p \ge 11$. -/
theorem isPIntegral_prime_cube_mul_seqC (hp : 11 ≤ p) : IsPIntegral p ((p : ℚ) ^ 3 * seqC p) :=
  isPIntegral_prime_cube_mul_of_collapse hp isAperyRecurrence_seqC
    (fun _ hn ↦ isPIntegral_seqC hp hn) (fun _ hs hn ↦ seqC_zmod_eq_zero_of_mirror_le hp hs hn)

end

/-! ### Reversed recurrence and reflection formula (`eq:G-hat`, `lem:reflection`) -/

/-- Reversed scaling product $G_k = \prod_{j=1}^k \frac{a_{p-j}}{j^4}$ (`eq:G-hat`). -/
def revScaleG (p k : ℕ) : ℚ := ∏ j ∈ Finset.Icc 1 k, recCoeffA (p - j) / (j : ℚ) ^ 4

/-- Definitional equation for `revScaleG`. -/
theorem revScaleG_def (p k : ℕ) :
    revScaleG p k = ∏ j ∈ Finset.Icc 1 k, recCoeffA (p - j) / (j : ℚ) ^ 4 := by rfl

/-- Initial value $G_0 = 1$. -/
@[simp] theorem revScaleG_zero (p : ℕ) : revScaleG p 0 = 1 := by rw [revScaleG_def]; simp

/-- Step relation $G_{k+1} = G_k \cdot \frac{a_{p-k-1}}{(k+1)^4}$. -/
theorem revScaleG_succ (p k : ℕ) :
    revScaleG p (k + 1) = revScaleG p k * (recCoeffA (p - (k + 1)) / ((k : ℚ) + 1) ^ 4) := by
  rw [revScaleG_def, revScaleG_def,
    show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp)]
  push_cast; ring

/-- Reversed sequence $\widehat{u}_k = G_k \frac{u_{p-1-k}}{p}$ (`eq:G-hat`). -/
def revSeq (p : ℕ) (u : ℕ → ℚ) (k : ℕ) : ℚ := revScaleG p k * (u (p - 1 - k) / (p : ℚ))

/-- Definitional equation for `revSeq`. -/
theorem revSeq_def (p : ℕ) (u : ℕ → ℚ) (k : ℕ) :
    revSeq p u k = revScaleG p k * (u (p - 1 - k) / (p : ℚ)) := by rfl

/-- Initial value $\widehat{u}_0 = u_{p-1} / p$. -/
theorem revSeq_zero (p : ℕ) (u : ℕ → ℚ) : revSeq p u 0 = u (p - 1) / (p : ℚ) := by
  rw [revSeq_def, revScaleG_zero, one_mul, Nat.sub_zero]

section
variable {p : ℕ} [Fact p.Prime]

private lemma isPIntegral_revScaleG_term {j : ℕ} (hj0 : 0 < j) (hjp : j < p) :
    IsPIntegral p (recCoeffA (p - j) / (j : ℚ) ^ 4) := by
  rw [show (j : ℚ) ^ 4 = ((j ^ 4 : ℕ) : ℚ) by push_cast; rfl]
  exact isPIntegral_div_natCast (isPIntegral_recCoeffA (p - j)) (not_dvd_pow_four hj0 hjp)

/-- For prime $p \ge 11$ and $k < r$, $G_k$ is $p$-integral. -/
theorem isPIntegral_revScaleG_of_lt {k : ℕ} (hp : 11 ≤ p) (hk : k < quarterIndex p) :
    IsPIntegral p (revScaleG p k) := by
  rw [revScaleG_def]; have h2r := two_mul_quarterIndex_lt hp
  refine isPIntegral_prod fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj; exact isPIntegral_revScaleG_term (by omega) (by omega)

/-- For prime $p \ge 11$ and $k < r$, $G_k \not\equiv 0 \pmod{p}$. -/
theorem revScaleG_zmod_ne_zero_of_lt {k : ℕ} (hp : 11 ≤ p) (hk : k < quarterIndex p) :
    (revScaleG p k : ZMod p) ≠ 0 := by
  rw [revScaleG_def]; have h2r := two_mul_quarterIndex_lt hp
  rw [ratCast_zmod_prod fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; exact isPIntegral_revScaleG_term (by omega) (by omega),
    Finset.prod_ne_zero_iff]
  intro j hj; rw [Finset.mem_Icc] at hj
  have hj4_ne := zmod_pow_four_ne_zero (p := p) (n := j) (by omega) (by omega)
  rw [ratCast_zmod_div (isPIntegral_recCoeffA (p - j))
    (isPIntegral_pow (isPIntegral_natCast j) 4) hj4_ne]
  exact div_ne_zero
    (recCoeffA_zmod_ne_zero_of_gt_mirror hp (by rw [mirrorIndex_def]; omega) (by omega)) hj4_ne

private lemma recCoeffA_mirror_div_prime_pInt_and_zmod (hp : 11 ≤ p) :
    IsPIntegral p (recCoeffA (mirrorIndex p) / (p : ℚ)) ∧
      ((recCoeffA (mirrorIndex p) / (p : ℚ) : ℚ) : ZMod p) ≠ 0 := by
  set r := quarterIndex p with hr_def; set s := mirrorIndex p with hs_def
  have hr3 := three_le_quarterIndex hp; have h2r := two_mul_quarterIndex_lt hp
  have hs_eq : s = p - r := by rw [hs_def, mirrorIndex_def, hr_def]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h4s : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 4 * (s : ℚ) - (ε : ℚ) = 3 * (p : ℚ) := by
    rcases prime_four_cases (p := p) (by omega) with ⟨h1, _⟩ | ⟨h3, _⟩
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hq : 4 * (s : ℚ) = 3 * (p : ℚ) + 1 := by exact_mod_cast (by omega : 4 * s = 3 * p + 1)
      push_cast; linarith
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hq : 4 * (s : ℚ) + 1 = 3 * (p : ℚ) := by exact_mod_cast (by omega : 4 * s + 1 = 3 * p)
      push_cast; linarith
  rcases h4s with ⟨ε, hε, h4s⟩
  have hε2 : (ε : ℚ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hval : recCoeffA s / (p : ℚ) = ((12 * (s : ℤ) ^ 2 * (3 * (p : ℤ) + 2 * ε) : ℤ) : ℚ) := by
    rw [recCoeffA_def]
    have hfac : 16 * (s : ℚ) ^ 2 - 1 = (4 * (s : ℚ) - (ε : ℚ)) * (4 * (s : ℚ) + (ε : ℚ)) := by
      linear_combination hε2
    rw [hfac, h4s, show 4 * (s : ℚ) + (ε : ℚ) = 3 * (p : ℚ) + 2 * (ε : ℚ) by linarith]
    push_cast; field_simp; ring
  rw [hval]; refine ⟨isPIntegral_intCast _, ?_⟩
  rw [Rat.cast_intCast]; push_cast; rw [ZMod.natCast_self]
  rw [show 12 * (s : ZMod p) ^ 2 * (3 * 0 + 2 * (ε : ZMod p)) =
    ((3 : ℕ) : ZMod p) * ((8 : ℕ) : ZMod p) * (ε : ZMod p) * (s : ZMod p) ^ 2 by push_cast; ring]
  have hε_ne : (ε : ZMod p) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zmod_three_ne_zero (by omega))
    (zmod_natCast_ne_zero (by omega) (by omega))) hε_ne)
    (pow_ne_zero 2 (zmod_natCast_ne_zero (by omega) (by omega)))

private lemma revScaleG_quarter_div_prime_eq {q : ℕ} (hp : 11 ≤ q) :
    revScaleG q (quarterIndex q) / (q : ℚ) =
      revScaleG q (quarterIndex q - 1) *
        ((recCoeffA (mirrorIndex q) / (q : ℚ)) / ((quarterIndex q : ℚ) ^ 4)) := by
  set r := quarterIndex q; have hr3 := three_le_quarterIndex hp
  have hr_eq : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hr_eq, revScaleG_succ]
  rw [← hr_eq, show (((r - 1 : ℕ) : ℚ) + 1) = (r : ℚ) by exact_mod_cast hr_eq.symm,
    ← mirrorIndex_def]; ring

/-- For prime $p \ge 11$, $G_r / p$ is $p$-integral. -/
theorem isPIntegral_revScaleG_quarter_div_prime (hp : 11 ≤ p) :
    IsPIntegral p (revScaleG p (quarterIndex p) / (p : ℚ)) := by
  have hr3 := three_le_quarterIndex hp; have h2r := two_mul_quarterIndex_lt hp
  rw [revScaleG_quarter_div_prime_eq hp]
  refine isPIntegral_mul (isPIntegral_revScaleG_of_lt hp (by omega)) ?_
  rw [show (quarterIndex p : ℚ) ^ 4 = ((quarterIndex p ^ 4 : ℕ) : ℚ) by push_cast; rfl]
  exact isPIntegral_div_natCast (recCoeffA_mirror_div_prime_pInt_and_zmod hp).1
    (not_dvd_pow_four (by omega) (by omega))

/-- For prime $p \ge 11$, $G_r / p \not\equiv 0 \pmod{p}$. -/
theorem revScaleG_quarter_div_prime_zmod_ne_zero (hp : 11 ≤ p) :
    ((revScaleG p (quarterIndex p) / (p : ℚ) : ℚ) : ZMod p) ≠ 0 := by
  have hr3 := three_le_quarterIndex hp; have h2r := two_mul_quarterIndex_lt hp
  have hA := recCoeffA_mirror_div_prime_pInt_and_zmod hp
  have hr4_ne := zmod_pow_four_ne_zero (p := p) (n := quarterIndex p) (by omega) (by omega)
  rw [revScaleG_quarter_div_prime_eq hp,
    ratCast_zmod_mul (isPIntegral_revScaleG_of_lt hp (by omega))
      (isPIntegral_div hA.1 (isPIntegral_pow (isPIntegral_natCast _) 4) hr4_ne),
    ratCast_zmod_div hA.1 (isPIntegral_pow (isPIntegral_natCast _) 4) hr4_ne]
  exact mul_ne_zero (revScaleG_zmod_ne_zero_of_lt hp (by omega)) (div_ne_zero hA.2 hr4_ne)

/-- For any $p$-integral sequence $u$ vanishing modulo $p$ on $[p - r, p - 1]$, the reversed
sequence $\widehat{u}_k$ is $p$-integral for all $0 \le k \le r$. -/
theorem isPIntegral_revSeq {u : ℕ → ℚ} (hp : 11 ≤ p) (hint : ∀ n ≤ p - 1, IsPIntegral p (u n))
    (hzero : ∀ n, mirrorIndex p ≤ n → n ≤ p - 1 → (u n : ZMod p) = 0)
    {k : ℕ} (hk : k ≤ quarterIndex p) : IsPIntegral p (revSeq p u k) := by
  by_cases hlt : k < quarterIndex p
  · rw [revSeq_def]; refine isPIntegral_mul (isPIntegral_revScaleG_of_lt hp hlt) ?_
    exact (isPIntegral_div_prime_iff (hint (p - 1 - k) (by omega))).mpr
      (hzero (p - 1 - k) (by rw [mirrorIndex_def]; omega) (by omega))
  · obtain rfl : k = quarterIndex p := by omega
    rw [revSeq_def, show revScaleG p (quarterIndex p) * (u (p - 1 - quarterIndex p) / (p : ℚ)) =
      (revScaleG p (quarterIndex p) / (p : ℚ)) * u (p - 1 - quarterIndex p) by ring]
    exact isPIntegral_mul (isPIntegral_revScaleG_quarter_div_prime hp)
      (hint (p - 1 - quarterIndex p) (by omega))

/-- $\widehat{A}_k$ is $p$-integral for all $0 \le k \le r$. -/
theorem isPIntegral_revSeq_seqA {k : ℕ} (hp : 11 ≤ p) (hk : k ≤ quarterIndex p) :
    IsPIntegral p (revSeq p seqA k) :=
  isPIntegral_revSeq hp (fun _ hn ↦ isPIntegral_seqA hp hn)
    (fun _ hs hn ↦ seqA_zmod_eq_zero_of_mirror_le hp hs hn) hk

/-- $\widehat{C}_k$ is $p$-integral for all $0 \le k \le r$. -/
theorem isPIntegral_revSeq_seqC {k : ℕ} (hp : 11 ≤ p) (hk : k ≤ quarterIndex p) :
    IsPIntegral p (revSeq p seqC k) :=
  isPIntegral_revSeq hp (fun _ hn ↦ isPIntegral_seqC hp hn)
    (fun _ hs hn ↦ seqC_zmod_eq_zero_of_mirror_le hp hs hn) hk

end

private lemma revSeq_recurrence_zmod {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ} (hp : 11 ≤ p)
    (hu : IsAperyRecurrence u) (hint : ∀ n ≤ p - 1, IsPIntegral p (u n))
    (hzero : ∀ n, mirrorIndex p ≤ n → n ≤ p - 1 → (u n : ZMod p) = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < quarterIndex p) :
    (recCoeffA k : ZMod p) * (revSeq p u (k - 1) : ZMod p) -
      (recCoeffP k : ZMod p) * (revSeq p u k : ZMod p) +
      ((k : ZMod p) + 1) ^ 4 * (revSeq p u (k + 1) : ZMod p) = 0 := by
  have h2r := two_mul_quarterIndex_lt hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hk10 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hrec := hu.apply (p - 1 - k) (by omega)
  rw [show p - 1 - k - 1 = p - 1 - (k + 1) by omega,
    show p - 1 - k + 1 = p - 1 - (k - 1) by omega,
    show (((p - 1 - k : ℕ) : ℚ) + 1) = ((p - k : ℕ) : ℚ) by
      exact_mod_cast (show p - 1 - k + 1 = p - k by omega)] at hrec
  have hGk1 : revScaleG p (k + 1) =
      revScaleG p k * (recCoeffA (p - 1 - k) / ((k : ℚ) + 1) ^ 4) := by
    rw [revScaleG_succ, show p - (k + 1) = p - 1 - k by omega]
  have hGk : revScaleG p k = revScaleG p (k - 1) * (recCoeffA (p - k) / (k : ℚ) ^ 4) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, revScaleG_succ]
    rw [← hk_eq, show (((k - 1 : ℕ) : ℚ) + 1) = (k : ℚ) by exact_mod_cast hk_eq.symm]
  have hq : ((((p - k : ℕ) : ℚ) ^ 4 / (k : ℚ) ^ 4) * recCoeffA (p - k)) * revSeq p u (k - 1) -
      recCoeffP (p - 1 - k) * revSeq p u k + ((k : ℚ) + 1) ^ 4 * revSeq p u (k + 1) = 0 := by
    rw [revSeq_def, revSeq_def, revSeq_def, hGk1, hGk]
    have hfac := congrArg
      (revScaleG p (k - 1) * (recCoeffA (p - k) / (k : ℚ) ^ 4) / (p : ℚ) * ·) hrec
    rw [mul_zero] at hfac; field_simp at hfac ⊢; linear_combination hfac
  have hk4_ne := zmod_pow_four_ne_zero (p := p) (n := k) (by omega) (by omega)
  have hrat := isPIntegral_div (isPIntegral_pow (isPIntegral_natCast (p := p) (p - k)) 4)
    (isPIntegral_pow (isPIntegral_natCast (p := p) k) 4) hk4_ne
  have hrat_zmod : ((((p - k : ℕ) : ℚ) ^ 4 / (k : ℚ) ^ 4 : ℚ) : ZMod p) = 1 := by
    rw [ratCast_zmod_div (isPIntegral_pow (isPIntegral_natCast _) 4)
        (isPIntegral_pow (isPIntegral_natCast _) 4) hk4_ne,
      ratCast_zmod_pow (isPIntegral_natCast _) 4, ratCast_zmod_pow (isPIntegral_natCast _) 4,
      Rat.cast_natCast, Rat.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
      show (-(k : ZMod p)) ^ 4 = (k : ZMod p) ^ 4 by ring,
      div_self (pow_ne_zero 4 (zmod_natCast_ne_zero (by omega) (by omega)))]
  have hc1 := isPIntegral_mul hrat (isPIntegral_recCoeffA (p := p) (p - k))
  have hu0 := isPIntegral_revSeq hp hint hzero (k := k - 1) (by omega)
  have hu1 := isPIntegral_revSeq hp hint hzero (k := k) (by omega)
  have hu2 := isPIntegral_revSeq hp hint hzero (k := k + 1) (by omega)
  have hk14 : IsPIntegral p (((k : ℚ) + 1) ^ 4) :=
    isPIntegral_pow (isPIntegral_add (isPIntegral_natCast k) isPIntegral_one) 4
  have hcast := congrArg (Rat.cast (K := ZMod p)) hq
  rw [Rat.cast_zero, ratCast_zmod_add (isPIntegral_sub (isPIntegral_mul hc1 hu0)
      (isPIntegral_mul (isPIntegral_recCoeffP _) hu1)) (isPIntegral_mul hk14 hu2),
    ratCast_zmod_sub (isPIntegral_mul hc1 hu0) (isPIntegral_mul (isPIntegral_recCoeffP _) hu1),
    ratCast_zmod_mul hc1 hu0, ratCast_zmod_mul hrat (isPIntegral_recCoeffA _), hrat_zmod, one_mul,
    recCoeffA_sub_zmod (by omega), ratCast_zmod_mul (isPIntegral_recCoeffP _) hu1,
    recCoeffP_sub_one_sub_zmod (by omega), ratCast_zmod_mul hk14 hu2,
    ratCast_zmod_pow (isPIntegral_add (isPIntegral_natCast k) isPIntegral_one) 4,
    ratCast_zmod_add (isPIntegral_natCast k) isPIntegral_one, Rat.cast_natCast, Rat.cast_one]
    at hcast
  exact hcast

/-- Reflection formula (`lem:reflection`, `eq:hat-solution`): for any $p$-integral solution $u$
of the Apéry recurrence vanishing modulo $p$ on $[p - r, p - 1]$, and every $0 \le k \le r$,
$\widehat{u}_k \equiv (u_{p-1}/p) A_k - (p^3 u_p) C_k \pmod{p}$. -/
theorem revSeq_reflection {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ} (hp : 11 ≤ p)
    (hu : IsAperyRecurrence u) (hint : ∀ n ≤ p - 1, IsPIntegral p (u n))
    (hzero : ∀ n, mirrorIndex p ≤ n → n ≤ p - 1 → (u n : ZMod p) = 0)
    {k : ℕ} (hk : k ≤ quarterIndex p) :
    (revSeq p u k : ZMod p) = ((u (p - 1) / (p : ℚ) : ℚ) : ZMod p) * (seqA k : ZMod p) -
      (((p : ℚ) ^ 3 * u p : ℚ) : ZMod p) * (seqC k : ZMod p) := by
  let α : ZMod p := ((u (p - 1) / (p : ℚ) : ℚ) : ZMod p)
  let β : ZMod p := (((p : ℚ) ^ 3 * u p : ℚ) : ZMod p)
  let f : ℕ → ZMod p := fun m ↦ α * (seqA m : ZMod p) - β * (seqC m : ZMod p)
  change (revSeq p u k : ZMod p) = f k
  have h2r := two_mul_quarterIndex_lt hp; have hms := mirrorIndex_le_sub_two hp
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [f, revSeq_zero, seqA_zero, seqC_zero, α]
    | 1 =>
      have hu1 := (isPIntegral_div_prime_iff (hint (p - 1) le_rfl)).mpr
        (hzero (p - 1) (by omega) le_rfl)
      have hstep := prime_cube_mul_eq_of_isAperyRecurrence (p := p) hu (by omega)
      rw [← (show revSeq p u 1 = recCoeffA (p - 1) * (u (p - 2) / (p : ℚ)) by
        rw [revSeq_def, show (1 : ℕ) = 0 + 1 from rfl, revScaleG_succ, revScaleG_zero,
          show p - 1 - 1 = p - 2 by omega]; norm_num)] at hstep
      have hcast := congrArg (Rat.cast (K := ZMod p)) hstep
      have hr3 := three_le_quarterIndex hp
      rw [ratCast_zmod_sub (isPIntegral_mul (isPIntegral_recCoeffP _) hu1)
          (isPIntegral_revSeq hp hint hzero (k := 1) (by omega)),
        ratCast_zmod_mul (isPIntegral_recCoeffP _) hu1,
        show (recCoeffP (p - 1) : ZMod p) = 6 by
          have hsym := recCoeffP_sub_one_sub_zmod (p := p) (k := 0) (by omega)
          rw [Nat.sub_zero] at hsym; rw [hsym, recCoeffP_zmod_eq]; norm_num] at hcast
      simp only [f, seqA_one, seqC_one, Rat.cast_ofNat, Rat.cast_one, mul_one, α, β]
      linear_combination hcast
    | m + 2 =>
      have hArec := aperyRecurrence_zmod isAperyRecurrence_seqA
        (fun _ hj ↦ isPIntegral_seqA hp hj) (n := m + 1) (by omega) (by omega)
      have hCrec := aperyRecurrence_zmod isAperyRecurrence_seqC
        (fun _ hj ↦ isPIntegral_seqC hp hj) (n := m + 1) (by omega) (by omega)
      have hUrec := revSeq_recurrence_zmod hp hu hint hzero (k := m + 1) (by omega) (by omega)
      have hm0 := ih m (by omega) (by omega); have hm1 := ih (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hArec hCrec hUrec
      have hdiff : (((m + 1 : ℕ) : ZMod p) + 1) ^ 4 *
          ((revSeq p u (m + 2) : ZMod p) - f (m + 2)) = 0 := by
        simp only [f] at hm0 hm1 ⊢
        linear_combination hUrec - α * hArec + β * hCrec -
          (recCoeffA (m + 1) : ZMod p) * hm0 + (recCoeffP (m + 1) : ZMod p) * hm1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
        (zmod_add_one_pow_four_ne_zero (by omega)))

/-! ### Endpoint congruences modulo $p^2$ (`eq:strong-main`) and Tasaka's conjecture -/

section
variable {p : ℕ} [Fact p.Prime]

private lemma seqA_pred_div_prime_eq_nat (hp : 5 ≤ p) :
    seqA (p - 1) / (p : ℚ) = ((aperyDoubleSum (p - 1) / p : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdvd : (aperyDoubleSum (p - 1) : ℚ) =
      (p : ℚ) * ((aperyDoubleSum (p - 1) / p : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' (prime_dvd_aperyDoubleSum_pred hp)).symm
  rw [seqA_eq_aperyDoubleSum, hdvd, mul_div_cancel_left₀ _ hp0]

/-- Endpoint quotient congruence $A_{p-1} / p \equiv -3 \pmod{p}$ for every prime $p \ge 5$. -/
theorem seqA_pred_div_prime_zmod (hp : 5 ≤ p) :
    ((seqA (p - 1) / (p : ℚ) : ℚ) : ZMod p) = -3 := by
  rw [seqA_pred_div_prime_eq_nat hp, Rat.cast_natCast]
  exact aperyDoubleSum_pred_div_prime_zmod hp

/-- For every prime $p$, $p^3 A_p \equiv 0 \pmod{p}$. -/
theorem prime_cube_mul_seqA_zmod : (((p : ℚ) ^ 3 * seqA p : ℚ) : ZMod p) = 0 := by
  rw [seqA_eq_aperyDoubleSum,
    show (p : ℚ) ^ 3 * (aperyDoubleSum p : ℚ) = ((p ^ 3 * aperyDoubleSum p : ℕ) : ℚ) by
      push_cast; rfl,
    Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by norm_num),
    zero_mul]

/-- For every prime $p \ge 11$, $p^3 C_p \equiv 1 \pmod{p}$. -/
theorem prime_cube_mul_seqC_zmod (hp : 11 ≤ p) : (((p : ℚ) ^ 3 * seqC p : ℚ) : ZMod p) = 1 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hw : (p : ℚ) ^ 2 * wronskian (p - 1) = (seqA (p - 1) / (p : ℚ)) * ((p : ℚ) ^ 3 * seqC p) -
      ((p : ℚ) ^ 3 * seqA p) * (seqC (p - 1) / (p : ℚ)) := by
    rw [wronskian_apply, show p - 1 + 1 = p by omega]; field_simp
  have hcast := congrArg (Rat.cast (K := ZMod p)) hw
  rw [prime_sq_mul_wronskian_pred_zmod (by omega), ratCast_zmod_sub
      (isPIntegral_mul (isPIntegral_seqA_pred_div_prime hp) (isPIntegral_prime_cube_mul_seqC hp))
      (isPIntegral_mul (isPIntegral_prime_cube_mul_seqA hp) (isPIntegral_seqC_pred_div_prime hp)),
    ratCast_zmod_mul (isPIntegral_seqA_pred_div_prime hp) (isPIntegral_prime_cube_mul_seqC hp),
    ratCast_zmod_mul (isPIntegral_prime_cube_mul_seqA hp) (isPIntegral_seqC_pred_div_prime hp),
    seqA_pred_div_prime_zmod (by omega), prime_cube_mul_seqA_zmod, zero_mul, sub_zero] at hcast
  exact mul_left_cancel₀ (neg_ne_zero.mpr (zmod_three_ne_zero (by omega)))
    (by linear_combination -hcast)

/-- Reflection specialization for `seqA`: $\widehat{A}_k \equiv -3 A_k \pmod{p}$ ($k \le r$). -/
theorem revSeq_seqA_zmod {k : ℕ} (hp : 11 ≤ p) (hk : k ≤ quarterIndex p) :
    (revSeq p seqA k : ZMod p) = -3 * (seqA k : ZMod p) := by
  rw [revSeq_reflection hp isAperyRecurrence_seqA (fun _ hn ↦ isPIntegral_seqA hp hn)
      (fun _ hs hn ↦ seqA_zmod_eq_zero_of_mirror_le hp hs hn) hk,
    seqA_pred_div_prime_zmod (by omega), prime_cube_mul_seqA_zmod, zero_mul, sub_zero]

/-- Reflection specialization for `seqC`:
$\widehat{C}_k \equiv (C_{p-1}/p) A_k - C_k \pmod{p}$ ($k \le r$). -/
theorem revSeq_seqC_zmod {k : ℕ} (hp : 11 ≤ p) (hk : k ≤ quarterIndex p) :
    (revSeq p seqC k : ZMod p) =
      ((seqC (p - 1) / (p : ℚ) : ℚ) : ZMod p) * (seqA k : ZMod p) - (seqC k : ZMod p) := by
  rw [revSeq_reflection hp isAperyRecurrence_seqC (fun _ hn ↦ isPIntegral_seqC hp hn)
      (fun _ hs hn ↦ seqC_zmod_eq_zero_of_mirror_le hp hs hn) hk,
    prime_cube_mul_seqC_zmod hp, one_mul]

/-- Endpoint congruence $C_{p-1} / p \equiv -\frac{2}{21} B_{p-3} \pmod{p}$ ($p \ge 11$). -/
theorem seqC_pred_div_prime_zmod (hp : 11 ≤ p) :
    ((seqC (p - 1) / (p : ℚ) : ℚ) : ZMod p) =
      -(2 / 21 : ZMod p) * (bernoulli (p - 3) : ZMod p) := by
  set r := quarterIndex p with hr_def
  have hrs := quarterIndex_lt_mirrorIndex hp
  have hrm : r ≤ p - 1 - r := by rw [mirrorIndex_def] at hrs; omega
  have hle : p - 1 - r ≤ p - 1 := by omega
  have hGr := isPIntegral_revScaleG_quarter_div_prime hp
  have hfreeze_end : (revSeq p seqC r : ZMod p) =
      (quarterLambda p : ZMod p) * (revSeq p seqA r : ZMod p) := by
    rw [show revSeq p seqC r = (revScaleG p r / (p : ℚ)) * seqC (p - 1 - r) by
        rw [revSeq_def]; ring,
      show revSeq p seqA r = (revScaleG p r / (p : ℚ)) * seqA (p - 1 - r) by
        rw [revSeq_def]; ring,
      ratCast_zmod_mul hGr (isPIntegral_seqC hp hle),
      ratCast_zmod_mul hGr (isPIntegral_seqA hp hle),
      seqC_eq_quarterLambda_mul_seqA_zmod hp hrm hle]; ring
  rw [revSeq_seqC_zmod hp le_rfl, revSeq_seqA_zmod hp le_rfl,
    seqC_eq_quarterLambda_mul_seqA_zmod hp le_rfl (by omega)] at hfreeze_end
  have hfac : (((seqC (p - 1) / (p : ℚ) : ℚ) : ZMod p) + 2 * (quarterLambda p : ZMod p)) *
      (seqA r : ZMod p) = 0 := by linear_combination hfreeze_end
  have hlin := (mul_eq_zero.mp hfac).resolve_right (seqA_quarter_zmod_ne_zero hp)
  have hlam := quarterLambda_zmod hp
  rw [div_eq_mul_inv (2 : ZMod p) 21]; linear_combination hlin - 2 * hlam

/-- Endpoint congruence modulo $p^2$ (`eq:strong-main`): $A_{p-1} \equiv -3 p \pmod{p^2}$. -/
theorem seqA_pred_mod_prime_sq (hp : 5 ≤ p) :
    IsPIntegral p ((seqA (p - 1) - (-3 * (p : ℚ))) / (p : ℚ) ^ 2) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hAdiv : IsPIntegral p (seqA (p - 1) / (p : ℚ)) := by
    rw [seqA_pred_div_prime_eq_nat hp]; exact isPIntegral_natCast _
  have h3 : IsPIntegral p (3 : ℚ) := isPIntegral_natCast 3
  rw [show (seqA (p - 1) - (-3 * (p : ℚ))) / (p : ℚ) ^ 2 =
      (seqA (p - 1) / (p : ℚ) + 3) / (p : ℚ) by field_simp; ring]
  refine (isPIntegral_div_prime_iff (isPIntegral_add hAdiv h3)).mpr ?_
  rw [ratCast_zmod_add hAdiv h3, seqA_pred_div_prime_zmod hp, Rat.cast_ofNat]; ring

/-- Endpoint congruence modulo $p^2$ (`eq:strong-main`):
$C_{p-1} \equiv -\frac{2p}{21} B_{p-3} \pmod{p^2}$ for every prime $p \ge 11$. -/
theorem seqC_pred_mod_prime_sq (hp : 11 ≤ p) :
    IsPIntegral p ((seqC (p - 1) - (-(2 * (p : ℚ) / 21) * bernoulli (p - 3))) / (p : ℚ) ^ 2) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h21_ne := zmod_21_ne_zero hp
  have h2 : IsPIntegral p (2 : ℚ) := isPIntegral_natCast 2
  have h21n : IsPIntegral p (21 : ℚ) := isPIntegral_natCast 21
  have h21 : IsPIntegral p (2 / 21 : ℚ) := isPIntegral_div h2 h21n (by simpa using h21_ne)
  have hB : IsPIntegral p (bernoulli (p - 3)) :=
    (isPIntegral_def p _).mpr (MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega))
  have hC := isPIntegral_seqC_pred_div_prime hp
  rw [show (seqC (p - 1) - (-(2 * (p : ℚ) / 21) * bernoulli (p - 3))) / (p : ℚ) ^ 2 =
      (seqC (p - 1) / (p : ℚ) + (2 / 21 : ℚ) * bernoulli (p - 3)) / (p : ℚ) by field_simp; ring]
  refine (isPIntegral_div_prime_iff (isPIntegral_add hC (isPIntegral_mul h21 hB))).mpr ?_
  rw [ratCast_zmod_add hC (isPIntegral_mul h21 hB), ratCast_zmod_mul h21 hB,
    ratCast_zmod_div h2 h21n (by simpa using h21_ne), seqC_pred_div_prime_zmod hp]
  push_cast; ring

/-- The endpoint ratio $C_{p-1} / A_{p-1}$ is $p$-integral for every prime $p \ge 11$. -/
theorem isPIntegral_seqC_pred_div_seqA_pred (hp : 11 ≤ p) :
    IsPIntegral p (seqC (p - 1) / seqA (p - 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [show seqC (p - 1) / seqA (p - 1) =
      (seqC (p - 1) / (p : ℚ)) / (seqA (p - 1) / (p : ℚ)) by field_simp]
  refine isPIntegral_div
    (isPIntegral_seqC_pred_div_prime hp) (isPIntegral_seqA_pred_div_prime hp) ?_
  rw [seqA_pred_div_prime_zmod (by omega)]; exact neg_ne_zero.mpr (zmod_three_ne_zero (by omega))

/-- Endpoint ratio congruence $C_{p-1} / A_{p-1} \equiv \frac{2}{63} B_{p-3} \pmod{p}$
($p \ge 11$). -/
theorem seqC_pred_div_seqA_pred_zmod (hp : 11 ≤ p) :
    ((seqC (p - 1) / seqA (p - 1) : ℚ) : ZMod p) =
      (2 / 63 : ZMod p) * (bernoulli (p - 3) : ZMod p) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h3 := zmod_three_ne_zero (p := p) (by omega)
  have h21 := zmod_21_ne_zero hp; have h63 := zmod_63_ne_zero hp
  rw [show seqC (p - 1) / seqA (p - 1) =
      (seqC (p - 1) / (p : ℚ)) / (seqA (p - 1) / (p : ℚ)) by field_simp,
    ratCast_zmod_div (isPIntegral_seqC_pred_div_prime hp) (isPIntegral_seqA_pred_div_prime hp)
      (by rw [seqA_pred_div_prime_zmod (by omega)]; exact neg_ne_zero.mpr h3),
    seqC_pred_div_prime_zmod hp, seqA_pred_div_prime_zmod (by omega)]
  field_simp [h3, h21, h63]; ring

end

/-- The endpoint ratio family $(C_{p-1} / A_{p-1} \bmod p)_p$ in $\mathcal{A}$. -/
noncomputable def aperyEndpointRatioKZ : MultipleZeta.KanekoZagierRing :=
  MultipleZeta.mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    ((seqC (p.1 - 1) / seqA (p.1 - 1) : ℚ) : ZMod p.1)

/-- Definitional equation for `aperyEndpointRatioKZ`. -/
theorem aperyEndpointRatioKZ_def :
    aperyEndpointRatioKZ = MultipleZeta.mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      ((seqC (p.1 - 1) / seqA (p.1 - 1) : ℚ) : ZMod p.1) := by rfl

/-- Tasaka's conjecture: $(C_{p-1} / A_{p-1})_p = \frac{2}{21} Z(3)$ in $\mathcal{A}$. -/
theorem tasaka_conjecture : aperyEndpointRatioKZ =
    MultipleZeta.ratToKanekoZagierRingHom (2 / 21) * MultipleZeta.bernoulliKanekoZagier 3 := by
  rw [aperyEndpointRatioKZ_def, MultipleZeta.bernoulliKanekoZagier_def,
    ← MultipleZeta.algebraMap_rat_eq_ratToKanekoZagierRingHom,
    show (2 / 21 : ℚ) = ((2 : ℤ) : ℚ) / ((21 : ℕ) : ℚ) by norm_num,
    MultipleZeta.algebraMap_rat_div_kanekoZagierRing 2 (b := 21) (by decide), ← map_mul]
  refine MultipleZeta.mkKanekoZagier_eq_of_forall_gt 10 fun p hp ↦ ?_
  let : Fact p.1.Prime := ⟨p.2⟩
  change ((seqC (p.1 - 1) / seqA (p.1 - 1) : ℚ) : ZMod p.1) = ((2 : ℤ) : ZMod p.1) *
    ((21 : ℕ) : ZMod p.1)⁻¹ * ((bernoulli (p.1 - 3) : ZMod p.1) / ((3 : ℕ) : ZMod p.1))
  have hp11 : 11 ≤ p.1 := by omega
  have h3 := zmod_three_ne_zero (p := p.1) (by omega)
  have h21 := zmod_21_ne_zero hp11; have h63 := zmod_63_ne_zero hp11
  rw [seqC_pred_div_seqA_pred_zmod hp11]; push_cast; field_simp [h3, h21, h63]; ring

end Papers.arxiv_2609_18271
