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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_28385.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_28385.ChasePeriodicity
import Papers.arxiv_2608_28385.NumberTheory

/-!
# Unconditional Separating-Words Upper Bound `O(m^(1/3) (log m)^3)`

This module gives an unconditional proof under standard Lean axioms of the `O(m^(1/3) polylog m)`
upper bound for the separating words problem (Chase 2020/2021, cited in `main.tex` L69, L90, L150,
L259, L279, L307), proving `sep u v = O(m^(1/3) (log₂ m)^3)`.

Combining `Papers.arxiv_2608_28385.ChasePeriodicity` with Chebyshev prime-product lower bounds
(`prod_primes_Ioc_ge_exp`) and Chebyshev polynomials `T_k`, we prove power-sum vanishing from
aligned residue counts (`power_sum_eq_of_mod_eq`), deduce a Chebyshev multiplicity bound on
`d`-separated sets (`chebyshev_power_sum_bound`), and conclude `chase_separating_words`.

## Main results

* `Papers.arxiv_2608_28385.chase_separating_words`: unconditional `O(m^(1/3) (log₂ m)^3)` upper
  bound on `sep u v` for all distinct binary words `u, v` of length at most `m ≥ 2`.
-/

public section

namespace Papers.arxiv_2608_28385

section PowerSumsAndChebyshev

private theorem int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {n : ℤ}
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD n]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- If two subsets `A', B' ⊆ range m` have equal residue-class cardinalities modulo every
`q ∈ [L, 8 * L]` (with `32 ^ 4 ≤ L`), then `∑_{a ∈ A'} a^k = ∑_{b ∈ B'} b^k` for every `k`
with `(k + 1) * log m < L`. -/
theorem power_sum_eq_of_mod_eq {A' B' : Finset ℕ} {m L k : ℕ}
    (hL : 32 ^ 4 ≤ L) (hm : 2 ≤ m)
    (hA : ∀ a ∈ A', a < m) (hB : ∀ b ∈ B', b < m)
    (hmod : ∀ q, L ≤ q → q ≤ 8 * L → ∀ r < q,
      (A'.filter (· % q = r)).card = (B'.filter (· % q = r)).card)
    (hk : ((k + 1 : ℕ) : ℝ) * Real.log (m : ℝ) < (L : ℝ)) :
    ∑ a ∈ A', (a : ℝ) ^ k = ∑ b ∈ B', (b : ℝ) ^ k := by
  let D : ℤ := ∑ a ∈ A', (a : ℤ) ^ k - ∑ b ∈ B', (b : ℤ) ^ k
  have hprime_dvd : ∀ p ∈ (Finset.Ioc L (8 * L)).filter Nat.Prime, (p : ℤ) ∣ D := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp_lo, hp_hi⟩, hp_prime⟩ := hp
    have hp_pos : 0 < p := hp_prime.pos
    have hsum_mod : ∀ S : Finset ℕ,
        (∑ x ∈ S, (x : ℤ) ^ k) ≡
          ∑ r ∈ Finset.range p, ((S.filter (· % p = r)).card : ℤ) * (r : ℤ) ^ k
            [ZMOD (p : ℤ)] := by
      intro S
      have hpart : ∑ x ∈ S, (x : ℤ) ^ k =
          ∑ r ∈ Finset.range p, ∑ x ∈ S.filter (· % p = r), (x : ℤ) ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := (· % p))
          (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hp_pos))]
      rw [hpart]
      apply int_modEq_sum
      intro r _
      have hconst : ∑ _x ∈ S.filter (· % p = r), (r : ℤ) ^ k =
          ((S.filter (· % p = r)).card : ℤ) * (r : ℤ) ^ k := by
        simp [Finset.sum_const]
      rw [← hconst]
      apply int_modEq_sum
      intro x hx
      have hxr : x % p = r := (Finset.mem_filter.mp hx).2
      have hmod_x : (x : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
        rw [← hxr]
        exact_mod_cast (Nat.mod_modEq x p).symm
      exact hmod_x.pow k
    have h1 := hsum_mod A'
    have h2 := hsum_mod B'
    have heq_rhs : ∑ r ∈ Finset.range p, ((A'.filter (· % p = r)).card : ℤ) * (r : ℤ) ^ k =
        ∑ r ∈ Finset.range p, ((B'.filter (· % p = r)).card : ℤ) * (r : ℤ) ^ k := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hmod p (le_of_lt hp_lo) hp_hi r (Finset.mem_range.mp hr)]
    rw [heq_rhs] at h1
    have hcongr : (∑ a ∈ A', (a : ℤ) ^ k) ≡ (∑ b ∈ B', (b : ℤ) ^ k) [ZMOD (p : ℤ)] :=
      h1.trans h2.symm
    exact Int.modEq_iff_dvd.mp hcongr.symm
  let P : ℕ := ((Finset.Ioc L (8 * L)).filter Nat.Prime).prod id
  have hP_dvd : (P : ℤ) ∣ D := by
    have hnat : P ∣ D.natAbs := by
      have hcop : (((Finset.Ioc L (8 * L)).filter Nat.Prime : Finset ℕ) : Set ℕ).Pairwise
          (fun a b => Nat.Coprime a b) := by
        intro a ha b hb hab
        exact (Nat.coprime_primes (Finset.mem_filter.mp ha).2
          (Finset.mem_filter.mp hb).2).mpr hab
      exact prod_dvd_of_pairwise_coprime hcop fun p hp =>
        Int.natCast_dvd.mp (hprime_dvd p hp)
    exact Int.natCast_dvd.mpr hnat
  have hA_card : A'.card ≤ m := by
    calc A'.card ≤ (Finset.range m).card :=
          Finset.card_le_card (fun a ha => Finset.mem_range.mpr (hA a ha))
      _ = m := Finset.card_range m
  have hB_card : B'.card ≤ m := by
    calc B'.card ≤ (Finset.range m).card :=
          Finset.card_le_card (fun b hb => Finset.mem_range.mpr (hB b hb))
      _ = m := Finset.card_range m
  have hA_sum_le : ∑ a ∈ A', (a : ℤ) ^ k ≤ (m : ℤ) ^ (k + 1) := by
    have h1 : ∑ a ∈ A', (a : ℤ) ^ k ≤ ∑ _a ∈ A', (m : ℤ) ^ k :=
      Finset.sum_le_sum fun a ha =>
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_of_lt (hA a ha)) k
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    calc ∑ a ∈ A', (a : ℤ) ^ k ≤ (A'.card : ℤ) * (m : ℤ) ^ k := h1
      _ ≤ (m : ℤ) * (m : ℤ) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) (by positivity)
      _ = (m : ℤ) ^ (k + 1) := by rw [pow_succ']
  have hB_sum_le : ∑ b ∈ B', (b : ℤ) ^ k ≤ (m : ℤ) ^ (k + 1) := by
    have h1 : ∑ b ∈ B', (b : ℤ) ^ k ≤ ∑ _b ∈ B', (m : ℤ) ^ k :=
      Finset.sum_le_sum fun b hb =>
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_of_lt (hB b hb)) k
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    calc ∑ b ∈ B', (b : ℤ) ^ k ≤ (B'.card : ℤ) * (m : ℤ) ^ k := h1
      _ ≤ (m : ℤ) * (m : ℤ) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (by positivity)
      _ = (m : ℤ) ^ (k + 1) := by rw [pow_succ']
  have hA_nonneg : (0 : ℤ) ≤ ∑ a ∈ A', (a : ℤ) ^ k := Finset.sum_nonneg fun _ _ => by positivity
  have hB_nonneg : (0 : ℤ) ≤ ∑ b ∈ B', (b : ℤ) ^ k := Finset.sum_nonneg fun _ _ => by positivity
  have hD_abs : D.natAbs ≤ m ^ (k + 1) := by
    have habs : (D.natAbs : ℤ) ≤ ((m ^ (k + 1) : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, Nat.cast_pow]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact Int.ofNat_le.mp habs
  have hP_gt : m ^ (k + 1) < P := by
    have h1 := prod_primes_Ioc_ge_exp hL
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2 : ((m ^ (k + 1) : ℕ) : ℝ) < Real.exp (L : ℝ) := by
      rw [Nat.cast_pow, ← Real.exp_log (pow_pos hm_pos (k + 1)), Real.log_pow]
      exact Real.exp_lt_exp.mpr hk
    exact_mod_cast lt_of_lt_of_le h2 h1
  have hD_zero : D = 0 := by
    by_contra hne
    have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hne
    have hle := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hP_dvd)
    omega
  have hint_eq : ∑ a ∈ A', (a : ℤ) ^ k = ∑ b ∈ B', (b : ℤ) ^ k := sub_eq_zero.mp hD_zero
  have hreal := congrArg (Int.cast (R := ℝ)) hint_eq
  simpa using hreal

/-- Extending equal power sums up to degree `< R` to every real polynomial of degree `< R`. -/
private theorem poly_sum_eq_of_power_sum_eq {A' B' : Finset ℕ} {R : ℕ}
    (hpow : ∀ k < R, ∑ a ∈ A', (a : ℝ) ^ k = ∑ b ∈ B', (b : ℝ) ^ k)
    (h : Polynomial ℝ) (hdeg : h.natDegree < R) :
    ∑ a ∈ A', h.eval (a : ℝ) = ∑ b ∈ B', h.eval (b : ℝ) := by
  have heval : ∀ S : Finset ℕ,
      ∑ x ∈ S, h.eval (x : ℝ) =
        ∑ k ∈ Finset.range R, h.coeff k * ∑ x ∈ S, (x : ℝ) ^ k := by
    intro S
    calc ∑ x ∈ S, h.eval (x : ℝ)
        = ∑ x ∈ S, ∑ k ∈ Finset.range R, h.coeff k * (x : ℝ) ^ k := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Polynomial.eval_eq_sum_range' hdeg]
      _ = ∑ k ∈ Finset.range R, ∑ x ∈ S, h.coeff k * (x : ℝ) ^ k := Finset.sum_comm
      _ = ∑ k ∈ Finset.range R, h.coeff k * ∑ x ∈ S, (x : ℝ) ^ k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum]
  rw [heval A', heval B']
  apply Finset.sum_congr rfl
  intro k hk
  rw [hpow k (Finset.mem_range.mp hk)]

/-- Chebyshev polynomial bound on `[-1, 1]`: `|T_k(y)| ≤ 1`. -/
private theorem abs_chebyshev_T_eval_le_one (k : ℕ) {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval y| ≤ 1 := by
  have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hy1 hy2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Closed form of Chebyshev polynomials for `t ≥ 1`:
`T_k(t) = ((t + √(t² - 1))^k + (t - √(t² - 1))^k) / 2`. -/
private theorem chebyshev_T_eval_eq_avg (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t =
      ((t + Real.sqrt (t ^ 2 - 1)) ^ k + (t - Real.sqrt (t ^ 2 - 1)) ^ k) / 2 := by
  set r₁ := t + Real.sqrt (t ^ 2 - 1)
  set r₂ := t - Real.sqrt (t ^ 2 - 1)
  have hsq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hprod : r₁ * r₂ = 1 := by
    dsimp [r₁, r₂]
    nlinarith
  have hsum : r₁ + r₂ = 2 * t := by
    dsimp [r₁, r₂]
    ring
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, pow_one]
      linarith
    | n + 2 =>
      have hrec := Polynomial.Chebyshev.T_add_two (R := ℝ) (n : ℤ)
      have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
      rw [hcast, hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [← hcast1, ih1, ih0]
      have hstep : 2 * t * ((r₁ ^ (n + 1) + r₂ ^ (n + 1)) / 2) - (r₁ ^ n + r₂ ^ n) / 2 =
          (r₁ ^ (n + 2) + r₂ ^ (n + 2)) / 2 := by
        rw [← hsum]
        have : (r₁ + r₂) * (r₁ ^ (n + 1) + r₂ ^ (n + 1)) - (r₁ ^ n + r₂ ^ n) =
            r₁ ^ (n + 2) + r₂ ^ (n + 2) + (r₁ * r₂ - 1) * (r₁ ^ n + r₂ ^ n) := by ring
        rw [hprod] at this
        linarith
      exact hstep

/-- Lower bound on Chebyshev polynomials for `t ≥ 1`:
`(t + √(t² - 1))^k / 2 ≤ T_k(t)`. -/
private theorem chebyshev_T_eval_ge_half_pow (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (t + Real.sqrt (t ^ 2 - 1)) ^ k / 2 ≤ (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t := by
  rw [chebyshev_T_eval_eq_avg k ht]
  have hsqrt_le : Real.sqrt (t ^ 2 - 1) ≤ t := by
    calc Real.sqrt (t ^ 2 - 1) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = t := Real.sqrt_sq (by linarith)
  have hnonneg : 0 ≤ (t - Real.sqrt (t ^ 2 - 1)) ^ k := pow_nonneg (by linarith) k
  linarith

/-- Parity of `T_k`: `|T_k(-t)| = |T_k(t)|`. -/
private theorem abs_chebyshev_T_eval_neg (k : ℕ) (t : ℝ) :
    |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (-t)| =
      |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t| := by
  have hsign : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (-t) =
      (-1 : ℝ) ^ n * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      match n with
      | 0 => simp [Polynomial.Chebyshev.T_zero]
      | 1 => simp [Polynomial.Chebyshev.T_one]
      | j + 2 =>
        have hcast : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by omega
        have hcast1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
        rw [hcast, Polynomial.Chebyshev.T_add_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, ← hcast1, ihn (j + 1) (by omega), ihn j (by omega)]
        ring
  rw [hsign k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Elementary exponential bound `exp x ≤ 1 + 2 * x` for `0 ≤ x ≤ 1 / 2`. -/
private theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [le_inv_comm₀ hexp_pos hpos]
    exact h1
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ hpos (by linarith)]
    rw [← one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * x)]
    nlinarith
  exact le_trans h2 h3

/-- **Chebyshev Power-Sum Multiplicity Bound** for `d`-separated sets `A', B' ⊆ range m`:
if `A'` and `B'` are disjoint, nonempty, `d`-separated (`2 ≤ d ≤ m / 4`), and have identical
power sums for all degrees `< R` (`R ≥ 3`), then `(R - 2) * √(d / m) ≤ log (4 * m^2)`. -/
theorem chebyshev_power_sum_bound {A' B' : Finset ℕ} {m d R : ℕ}
    (hm : 4 * d ≤ m) (hd : 2 ≤ d) (hR : 3 ≤ R)
    (hA : ∀ a ∈ A', a < m) (hB : ∀ b ∈ B', b < m)
    (hdisj : Disjoint A' B')
    (hne : (A' ∪ B').Nonempty)
    (hsepA : ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ < a₂ → d < a₂ - a₁)
    (hsepB : ∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ < b₂ → d < b₂ - b₁)
    (hpow : ∀ k < R, ∑ a ∈ A', (a : ℝ) ^ k = ∑ b ∈ B', (b : ℝ) ^ k) :
    ((R - 2 : ℕ) : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ)) ≤ Real.log (4 * (m : ℝ) ^ 2) := by
  suffices hmain : ∀ (X Y : Finset ℕ),
      (∀ a ∈ X, a < m) → (∀ b ∈ Y, b < m) → Disjoint X Y →
      (∀ a₁ ∈ X, ∀ a₂ ∈ X, a₁ < a₂ → d < a₂ - a₁) →
      (∀ b₁ ∈ Y, ∀ b₂ ∈ Y, b₁ < b₂ → d < b₂ - b₁) →
      (∀ k < R, ∑ a ∈ X, (a : ℝ) ^ k = ∑ b ∈ Y, (b : ℝ) ^ k) →
      ∀ j₀ ∈ X, (∀ x ∈ X ∪ Y, j₀ ≤ x) →
      ((R - 2 : ℕ) : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ)) ≤ Real.log (4 * (m : ℝ) ^ 2) by
    let j₀ := (A' ∪ B').min' hne
    have hj₀_mem : j₀ ∈ A' ∪ B' := Finset.min'_mem _ hne
    have hj₀_le : ∀ x ∈ A' ∪ B', j₀ ≤ x := fun x hx => Finset.min'_le _ x hx
    rcases Finset.mem_union.mp hj₀_mem with hja | hjb
    · exact hmain A' B' hA hB hdisj hsepA hsepB hpow j₀ hja hj₀_le
    · exact hmain B' A' hB hA hdisj.symm hsepB hsepA
        (fun k hk => (hpow k hk).symm) j₀ hjb (fun x hx => hj₀_le x (by
          rw [Finset.union_comm]; exact hx))
  intro X Y hX hY hXY hsepX hsepY hpowXY j₀ hj₀X hj₀_le
  have hjm : j₀ + d < m := by
    by_contra hge
    have hX_eq : X = {j₀} := by
      ext a
      simp only [Finset.mem_singleton]
      constructor
      · intro ha
        by_contra hne_a
        have hlt : j₀ < a := lt_of_le_of_ne (hj₀_le a (Finset.mem_union_left _ ha)) (Ne.symm hne_a)
        have := hsepX j₀ hj₀X a ha hlt
        have := hX a ha
        omega
      · rintro rfl; exact hj₀X
    have hcard_eq : (X.card : ℝ) = (Y.card : ℝ) := by
      simpa using hpowXY 0 (by omega)
    have hY_card : Y.card = 1 := by
      rw [hX_eq, Finset.card_singleton] at hcard_eq
      exact_mod_cast hcard_eq.symm
    obtain ⟨b, hbY⟩ := Finset.card_eq_one.mp hY_card
    have hj_lt_b : j₀ < b := by
      have hle : j₀ ≤ b := hj₀_le b (Finset.mem_union_right _ (by rw [hbY]; simp))
      have hne_jb : j₀ ≠ b := by
        intro heq
        subst heq
        exact Finset.disjoint_left.mp hXY hj₀X (by rw [hbY]; simp)
      omega
    have hsum1 := hpowXY 1 (by omega)
    rw [hX_eq, hbY] at hsum1
    simp only [Finset.sum_singleton, pow_one] at hsum1
    have : (j₀ : ℝ) < (b : ℝ) := by exact_mod_cast hj_lt_b
    linarith
  let Y_near := Y.filter (· < j₀ + d)
  have hY_near_card : Y_near.card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < Y_near.card := by omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hne12⟩ := Finset.one_lt_card.mp h1lt
    simp only [Y_near, Finset.mem_filter] at hb₁ hb₂
    have hj1 : j₀ < b₁ := lt_of_le_of_ne (hj₀_le b₁ (Finset.mem_union_right _ hb₁.1))
      (fun heq => Finset.disjoint_left.mp hXY (heq ▸ hj₀X) hb₁.1)
    have hj2 : j₀ < b₂ := lt_of_le_of_ne (hj₀_le b₂ (Finset.mem_union_right _ hb₂.1))
      (fun heq => Finset.disjoint_left.mp hXY (heq ▸ hj₀X) hb₂.1)
    rcases lt_or_gt_of_ne hne12 with hlt | hgt'
    · have := hsepY b₁ hb₁.1 b₂ hb₂.1 hlt; omega
    · have := hsepY b₂ hb₂.1 b₁ hb₁.1 hgt'; omega
  let b₁ : ℕ := if hneY : Y_near.Nonempty then Y_near.min' hneY else j₀ + 1
  have hb₁_gt : j₀ < b₁ := by
    dsimp [b₁]
    split_ifs with hneY
    · have hmem := (Finset.mem_filter.mp (Finset.min'_mem Y_near hneY)).1
      exact lt_of_le_of_ne (hj₀_le _ (Finset.mem_union_right _ hmem))
        (fun heq => Finset.disjoint_left.mp hXY (heq ▸ hj₀X) hmem)
    · omega
  have hb₁_lt_m : b₁ < m := by
    dsimp [b₁]
    split_ifs with hneY
    · exact hY _ (Finset.mem_filter.mp (Finset.min'_mem Y_near hneY)).1
    · omega
  have hY_rest_ge : ∀ b ∈ Y, b ≠ b₁ → j₀ + d ≤ b := by
    intro b hb hne_b
    by_contra hlt
    have hb_near : b ∈ Y_near := Finset.mem_filter.mpr ⟨hb, by omega⟩
    have hneY : Y_near.Nonempty := ⟨b, hb_near⟩
    have hb₁_eq : b₁ = Y_near.min' hneY := by simp [b₁, hneY]
    have hmin_mem : b₁ ∈ Y_near := hb₁_eq ▸ Finset.min'_mem Y_near hneY
    have hcard2 : 2 ≤ Y_near.card :=
      Finset.one_lt_card.mpr ⟨b, hb_near, b₁, hmin_mem, hne_b⟩
    omega
  have hX_rest_ge : ∀ a ∈ X, a ≠ j₀ → j₀ + d ≤ a := by
    intro a ha hne_a
    have hlt : j₀ < a := lt_of_le_of_ne (hj₀_le a (Finset.mem_union_left _ ha)) (Ne.symm hne_a)
    have := hsepX j₀ hj₀X a ha hlt
    omega
  let k : ℕ := R - 2
  let α : ℝ := ((j₀ + d : ℕ) : ℝ)
  let β : ℝ := (m : ℝ)
  have hαβ : α < β := by
    dsimp only [α, β]
    exact_mod_cast hjm
  have hden_pos : 0 < β - α := sub_pos.mpr hαβ
  let φ : Polynomial ℝ :=
    Polynomial.C (2 / (β - α)) * Polynomial.X - Polynomial.C ((β + α) / (β - α))
  let h : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C (b₁ : ℝ)) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp φ
  have hφ_deg : φ.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp
    · simp
  have hdeg_h : h.natDegree < R := by
    have h1 : (Polynomial.X - Polynomial.C (b₁ : ℝ)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_) <;> simp
    have h2 : ((Polynomial.Chebyshev.T ℝ (k : ℤ)).comp φ).natDegree ≤ k := by
      refine le_trans Polynomial.natDegree_comp_le ?_
      rw [Polynomial.Chebyshev.natDegree_T]
      have : (k : ℤ).natAbs = k := Int.natAbs_natCast k
      rw [this]
      exact le_trans (Nat.mul_le_mul_left k hφ_deg) (by simp)
    have h3 : h.natDegree ≤ 1 + k := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1 h2)
    omega
  have heq_h := poly_sum_eq_of_power_sum_eq hpowXY h hdeg_h
  have hφ_eval : ∀ x : ℝ, φ.eval x = (2 * x - (β + α)) / (β - α) := by
    intro x
    simp only [φ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hh_eval : ∀ x : ℝ,
      h.eval x = (x - (b₁ : ℝ)) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (φ.eval x) := by
    intro x
    simp only [h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_comp]
  have hh_b1 : h.eval (b₁ : ℝ) = 0 := by
    rw [hh_eval, sub_self, zero_mul]
  have hX_split : ∑ a ∈ X, h.eval (a : ℝ) = h.eval (j₀ : ℝ) + ∑ a ∈ X.erase j₀, h.eval (a : ℝ) :=
    (Finset.add_sum_erase X (fun a => h.eval (a : ℝ)) hj₀X).symm
  have hY_erase : ∑ b ∈ Y, h.eval (b : ℝ) = ∑ b ∈ Y.erase b₁, h.eval (b : ℝ) := by
    by_cases hb1Y : b₁ ∈ Y
    · rw [← Finset.add_sum_erase Y (fun b => h.eval (b : ℝ)) hb1Y, hh_b1, zero_add]
    · rw [Finset.erase_eq_of_notMem hb1Y]
  have h_iso : h.eval (j₀ : ℝ) =
      ∑ b ∈ Y.erase b₁, h.eval (b : ℝ) - ∑ a ∈ X.erase j₀, h.eval (a : ℝ) := by
    linarith
  have hbound_pt : ∀ x : ℕ, j₀ + d ≤ x → x < m → |h.eval (x : ℝ)| ≤ (m : ℝ) := by
    intro x hx_lo hx_hi
    rw [hh_eval, abs_mul]
    have hx_lo_r : α ≤ (x : ℝ) := by
      dsimp only [α]
      exact_mod_cast hx_lo
    have hx_hi_r : (x : ℝ) ≤ β := by
      dsimp only [β]
      exact_mod_cast le_of_lt hx_hi
    have hφ_lo : -1 ≤ φ.eval (x : ℝ) := by
      rw [hφ_eval, le_div_iff₀ hden_pos]
      linarith
    have hφ_hi : φ.eval (x : ℝ) ≤ 1 := by
      rw [hφ_eval, div_le_iff₀ hden_pos]
      linarith
    have hT_le : |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (φ.eval (x : ℝ))| ≤ 1 :=
      abs_chebyshev_T_eval_le_one k hφ_lo hφ_hi
    have hdiff_le : |(x : ℝ) - (b₁ : ℝ)| ≤ (m : ℝ) := by
      have h1 : (0 : ℝ) ≤ (x : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (b₁ : ℝ) := by positivity
      have h3 : (b₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hb₁_lt_m
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(x : ℝ) - (b₁ : ℝ)| * |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (φ.eval (x : ℝ))|
        ≤ (m : ℝ) * 1 := mul_le_mul hdiff_le hT_le (abs_nonneg _) (by positivity)
      _ = (m : ℝ) := mul_one _
  have hX_card : (X.erase j₀).card ≤ m := by
    calc (X.erase j₀).card ≤ X.card := Finset.card_erase_le
      _ ≤ (Finset.range m).card := Finset.card_le_card (fun a ha => Finset.mem_range.mpr (hX a ha))
      _ = m := Finset.card_range m
  have hY_card : (Y.erase b₁).card ≤ m := by
    calc (Y.erase b₁).card ≤ Y.card := Finset.card_erase_le
      _ ≤ (Finset.range m).card := Finset.card_le_card (fun b hb => Finset.mem_range.mpr (hY b hb))
      _ = m := Finset.card_range m
  have hRHS : |h.eval (j₀ : ℝ)| ≤ 2 * (m : ℝ) ^ 2 := by
    rw [h_iso]
    have h1 : |∑ b ∈ Y.erase b₁, h.eval (b : ℝ)| ≤ (m : ℝ) ^ 2 := by
      calc |∑ b ∈ Y.erase b₁, h.eval (b : ℝ)|
          ≤ ∑ b ∈ Y.erase b₁, |h.eval (b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ Y.erase b₁, (m : ℝ) := Finset.sum_le_sum fun b hb => by
            obtain ⟨hne_b, hbY⟩ := Finset.mem_erase.mp hb
            exact hbound_pt b (hY_rest_ge b hbY hne_b) (hY b hbY)
        _ = ((Y.erase b₁).card : ℝ) * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hY_card) (by positivity)
        _ = (m : ℝ) ^ 2 := by ring
    have h2 : |∑ a ∈ X.erase j₀, h.eval (a : ℝ)| ≤ (m : ℝ) ^ 2 := by
      calc |∑ a ∈ X.erase j₀, h.eval (a : ℝ)|
          ≤ ∑ a ∈ X.erase j₀, |h.eval (a : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ X.erase j₀, (m : ℝ) := Finset.sum_le_sum fun a ha => by
            obtain ⟨hne_a, haX⟩ := Finset.mem_erase.mp ha
            exact hbound_pt a (hX_rest_ge a haX hne_a) (hX a haX)
        _ = ((X.erase j₀).card : ℝ) * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hX_card) (by positivity)
        _ = (m : ℝ) ^ 2 := by ring
    calc |∑ b ∈ Y.erase b₁, h.eval (b : ℝ) - ∑ a ∈ X.erase j₀, h.eval (a : ℝ)|
        ≤ |∑ b ∈ Y.erase b₁, h.eval (b : ℝ)| + |∑ a ∈ X.erase j₀, h.eval (a : ℝ)| :=
          abs_sub _ _
      _ ≤ (m : ℝ) ^ 2 + (m : ℝ) ^ 2 := add_le_add h1 h2
      _ = 2 * (m : ℝ) ^ 2 := by ring
  let t : ℝ := -φ.eval (j₀ : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ht_ge : 1 + 2 * ((d : ℝ) / (m : ℝ)) ≤ t := by
    have h1 : t = 1 + 2 * (d : ℝ) / (β - α) := by
      dsimp [t]
      rw [hφ_eval]
      have hα_eq : α = (j₀ : ℝ) + (d : ℝ) := by dsimp [α]; push_cast; ring
      field_simp
      linarith
    rw [h1]
    have hden_le : β - α ≤ (m : ℝ) := by
      dsimp [α, β]
      have : (0 : ℝ) ≤ ((j₀ + d : ℕ) : ℝ) := by positivity
      linarith
    have hdiv : 2 * (d : ℝ) / (m : ℝ) ≤ 2 * (d : ℝ) / (β - α) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    rw [mul_div_assoc] at hdiv
    linarith
  have ht_ge_one : 1 ≤ t := by
    have : (0 : ℝ) ≤ 2 * ((d : ℝ) / (m : ℝ)) := by positivity
    linarith
  have hsqrt_dm_le : Real.sqrt ((d : ℝ) / (m : ℝ)) ≤ 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hm_pos]
    have : (4 : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hr_ge : Real.exp (Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ t + Real.sqrt (t ^ 2 - 1) := by
    have hsq_ge : 4 * ((d : ℝ) / (m : ℝ)) ≤ t ^ 2 - 1 := by
      have : 0 ≤ 2 * ((d : ℝ) / (m : ℝ)) := by positivity
      nlinarith
    have hsqrt_ge : 2 * Real.sqrt ((d : ℝ) / (m : ℝ)) ≤ Real.sqrt (t ^ 2 - 1) := by
      have h4 : 2 * Real.sqrt ((d : ℝ) / (m : ℝ)) = Real.sqrt (4 * ((d : ℝ) / (m : ℝ))) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_le_sqrt hsq_ge
    calc Real.exp (Real.sqrt ((d : ℝ) / (m : ℝ)))
        ≤ 1 + 2 * Real.sqrt ((d : ℝ) / (m : ℝ)) :=
          exp_le_one_add_two_mul (Real.sqrt_nonneg _) hsqrt_dm_le
      _ ≤ t + Real.sqrt (t ^ 2 - 1) := by linarith
  have hLHS : Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) / 2 ≤ |h.eval (j₀ : ℝ)| := by
    rw [hh_eval, abs_mul]
    have hdiff_ge1 : (1 : ℝ) ≤ |(j₀ : ℝ) - (b₁ : ℝ)| := by
      have h1 : (j₀ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast hb₁_gt
      rw [abs_of_neg (by linarith)]
      linarith
    have hT_ge : Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) / 2 ≤
        |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (φ.eval (j₀ : ℝ))| := by
      have hneg : φ.eval (j₀ : ℝ) = -t := by simp [t]
      rw [hneg, abs_chebyshev_T_eval_neg]
      have hge1 := chebyshev_T_eval_ge_half_pow k ht_ge_one
      have hexp_pow : Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) =
          (Real.exp (Real.sqrt ((d : ℝ) / (m : ℝ)))) ^ k := by
        rw [← Real.exp_nat_mul]
      have hge2 : (Real.exp (Real.sqrt ((d : ℝ) / (m : ℝ)))) ^ k / 2 ≤
          (t + Real.sqrt (t ^ 2 - 1)) ^ k / 2 :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hr_ge k) (by norm_num)
      have hge3 : Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) / 2 ≤
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t := by
        rw [hexp_pow]
        exact le_trans hge2 hge1
      exact le_trans hge3 (le_abs_self _)
    have hnonneg : 0 ≤ Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) / 2 := by positivity
    calc Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) / 2
        = 1 * (Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) / 2) := (one_mul _).symm
      _ ≤ |(j₀ : ℝ) - (b₁ : ℝ)| *
            |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (φ.eval (j₀ : ℝ))| :=
          mul_le_mul hdiff_ge1 hT_ge hnonneg (abs_nonneg _)
  have hcomb : Real.exp ((k : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 4 * (m : ℝ) ^ 2 := by
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hcomb
  rwa [Real.log_exp] at hlog

end PowerSumsAndChebyshev

section MainChaseTheorem

/-- Core contradiction step for Chase's bound: once an `(l / 2)`-aperiodic distinguishing subword
`w` of length `L ∈ {l, l + 1}` has identical aligned occurrence counts in `u` and `v` for all
`q ∈ [L, 8 * L]` and `r < q`, Chebyshev's power-sum bound yields `False`. -/
private theorem chase_aligned_counts_contradiction {u v w : List Bool} {n l pos : ℕ}
    (hu : u.length = n) (hv : v.length = n) (hn_ge : 10 ^ 24 ≤ n)
    (hl_ge : 32 ^ 4 ≤ l) (h4l : 4 * l + 4 ≤ n)
    (hl_lb : 20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) ≤ (l : ℝ))
    (hL_lo : l ≤ w.length)
    (hap_w : IsAperiodic w (l / 2))
    (hpos_le : pos + w.length ≤ n)
    (hpos_dist : ((u.drop pos).take w.length = w ∧ (v.drop pos).take w.length ≠ w) ∨
                 ((v.drop pos).take w.length = w ∧ (u.drop pos).take w.length ≠ w))
    (hmod_ne : ∀ q, w.length ≤ q → q ≤ 8 * w.length → ∀ r < q,
      alignedOccCount w u q r = alignedOccCount w v q r) : False := by
  let L := w.length
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 4 ≤ (n : ℝ) := by
      have hexp : Real.exp 4 < 100 := by
        have h2 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
        calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 3 ^ 4 := pow_lt_pow_left₀ h2 (le_of_lt (Real.exp_pos 1)) (by norm_num)
          _ < 100 := by norm_num
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by
        have : 100 ≤ n := le_trans (by norm_num) hn_ge
        exact_mod_cast this
      linarith
    have := Real.log_le_log (Real.exp_pos 4) h1
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn13_ge : (10 ^ 8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ((10 ^ 8 : ℝ) ^ (3 : ℕ)) ≤ (n : ℝ) := by
      have hcast : ((10 ^ 24 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith [show ((10 ^ 8 : ℝ) ^ (3 : ℕ)) = ((10 ^ 24 : ℕ) : ℝ) by norm_num]
    have h2 : (((10 ^ 8 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (((10 ^ 8 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) = (10 ^ 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hlogn43_ge : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  let A : Finset ℕ := (Finset.range n).filter
    fun j => j + L ≤ n ∧ (u.drop j).take L = w
  let B : Finset ℕ := (Finset.range n).filter
    fun j => j + L ≤ n ∧ (v.drop j).take L = w
  let A' := A \ B
  let B' := B \ A
  have hA'_sub : ∀ a ∈ A', a < n := fun a ha =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
  have hB'_sub : ∀ b ∈ B', b < n := fun b hb =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
  have hdisj : Disjoint A' B' :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hne_AB : (A' ∪ B').Nonempty := by
    rcases hpos_dist with ⟨hu_w, hv_w⟩ | ⟨hv_w, hu_w⟩
    · refine ⟨pos, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos_le, hu_w⟩
      · intro hmem
        exact hv_w (Finset.mem_filter.mp hmem).2.2
    · refine ⟨pos, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos_le, hv_w⟩
      · intro hmem
        exact hu_w (Finset.mem_filter.mp hmem).2.2
  have hmod_A'B' : ∀ q, L ≤ q → q ≤ 8 * L → ∀ r < q,
      (A'.filter (· % q = r)).card = (B'.filter (· % q = r)).card := by
    intro q hq_lo hq_hi r hr
    have heq := hmod_ne q hq_lo hq_hi r hr
    have hA_eq : (A.filter (· % q = r)).card = alignedOccCount w u q r := by
      rw [alignedOccCount_eq_filter, hu]
    have hB_eq : (B.filter (· % q = r)).card = alignedOccCount w v q r := by
      rw [alignedOccCount_eq_filter, hv]
    have hAf : (A.filter (· % q = r)).card =
        (A'.filter (· % q = r)).card + ((A ∩ B).filter (· % q = r)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [A', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨hA_mem, hmod⟩
          by_cases hB_mem : j ∈ B
          · exact Or.inr ⟨⟨hA_mem, hB_mem⟩, hmod⟩
          · exact Or.inl ⟨⟨hA_mem, hB_mem⟩, hmod⟩
        · rintro (⟨⟨hA_mem, _⟩, hmod⟩ | ⟨⟨hA_mem, _⟩, hmod⟩) <;> exact ⟨hA_mem, hmod⟩
      · rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [A', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at h1 h2
        exact h1.1.2 h2.1.2
    have hBf : (B.filter (· % q = r)).card =
        (B'.filter (· % q = r)).card + ((A ∩ B).filter (· % q = r)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [B', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨hB_mem, hmod⟩
          by_cases hA_mem : j ∈ A
          · exact Or.inr ⟨⟨hA_mem, hB_mem⟩, hmod⟩
          · exact Or.inl ⟨⟨hB_mem, hA_mem⟩, hmod⟩
        · rintro (⟨⟨hB_mem, _⟩, hmod⟩ | ⟨⟨_, hB_mem⟩, hmod⟩) <;> exact ⟨hB_mem, hmod⟩
      · rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [B', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at h1 h2
        exact h1.1.2 h2.1.1
    omega
  let R : ℕ := Nat.floor ((L : ℝ) / Real.log (n : ℝ)) - 1
  have hL_div_ge : 10 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) + 5 ≤
      (L : ℝ) / Real.log (n : ℝ) := by
    have hL_ge_lreal : 20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) ≤
        (L : ℝ) := le_trans hl_lb (by exact_mod_cast hL_lo)
    have hdiv_eq :
        (20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3)) / Real.log (n : ℝ) =
        20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) := by
      have hpow : (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) =
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) * Real.log (n : ℝ) := by
        calc (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3)
            = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 + 1) := by norm_num
          _ = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) * Real.log (n : ℝ) := by
              rw [Real.rpow_add hlogn_pos, Real.rpow_one]
      rw [hpow]
      field_simp [ne_of_gt hlogn_pos]
    have h1 : 20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) ≤
        (L : ℝ) / Real.log (n : ℝ) := by
      rw [← hdiv_eq]
      exact div_le_div_of_nonneg_right hL_ge_lreal (le_of_lt hlogn_pos)
    have hlog13_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hR_ge3 : 3 ≤ R := by
    have h1 : (5 : ℝ) ≤ (L : ℝ) / Real.log (n : ℝ) := by
      have : 0 ≤ 10 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) := by
        positivity
      linarith
    have h2 : 5 ≤ Nat.floor ((L : ℝ) / Real.log (n : ℝ)) := Nat.le_floor h1
    omega
  have hpow_eq : ∀ k < R, ∑ a ∈ A', (a : ℝ) ^ k = ∑ b ∈ B', (b : ℝ) ^ k := by
    intro k hk
    apply power_sum_eq_of_mod_eq (by omega) (by omega) hA'_sub hB'_sub hmod_A'B'
    have hk_le : (k + 1 : ℕ) ≤ R := hk
    have hR_lt : (R : ℝ) < (L : ℝ) / Real.log (n : ℝ) := by
      have hfl : (Nat.floor ((L : ℝ) / Real.log (n : ℝ)) : ℝ) ≤ (L : ℝ) / Real.log (n : ℝ) :=
        Nat.floor_le (by positivity)
      have hpos_fl : 1 ≤ Nat.floor ((L : ℝ) / Real.log (n : ℝ)) := by omega
      have hcast : (R : ℝ) = (Nat.floor ((L : ℝ) / Real.log (n : ℝ)) : ℝ) - 1 := by
        dsimp [R]
        rw [Nat.cast_sub hpos_fl]
        simp
      linarith
    have hk_lt : ((k + 1 : ℕ) : ℝ) < (L : ℝ) / Real.log (n : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hk_le) hR_lt
    exact (lt_div_iff₀ hlogn_pos).mp hk_lt
  have hsepA' : ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ < a₂ → l / 2 < a₂ - a₁ := by
    intro a₁ ha₁ a₂ ha₂ hlt
    have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₁).1
    have h2 := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₂).1
    exact aperiodic_occurrences_separated hap_w (by omega) (by omega) h1.2.2 h2.2.2 hlt
  have hsepB' : ∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ < b₂ → l / 2 < b₂ - b₁ := by
    intro b₁ hb₁ b₂ hb₂ hlt
    have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hb₁).1
    have h2 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hb₂).1
    exact aperiodic_occurrences_separated hap_w (by omega) (by omega) h1.2.2 h2.2.2 hlt
  have hcheb := chebyshev_power_sum_bound (d := l / 2) (m := n) (R := R)
    (by omega) (by omega) hR_ge3 hA'_sub hB'_sub hdisj hne_AB hsepA' hsepB' hpow_eq
  have hR2_ge : 10 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) ≤
      ((R - 2 : ℕ) : ℝ) := by
    have hfl_gt : (L : ℝ) / Real.log (n : ℝ) - 1 < (Nat.floor ((L : ℝ) / Real.log (n : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hcast : ((R - 2 : ℕ) : ℝ) = (Nat.floor ((L : ℝ) / Real.log (n : ℝ)) : ℝ) - 3 := by
      have hpos : 3 ≤ Nat.floor ((L : ℝ) / Real.log (n : ℝ)) := by omega
      have : R - 2 = Nat.floor ((L : ℝ) / Real.log (n : ℝ)) - 3 := by omega
      rw [this, Nat.cast_sub hpos]
      norm_num
    linarith
  have hd_ge : 5 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) ≤
      ((l / 2 : ℕ) : ℝ) := by
    have h1 : (l : ℝ) - 1 ≤ 2 * ((l / 2 : ℕ) : ℝ) := by
      have : l - 1 ≤ 2 * (l / 2) := by omega
      have hpos_l : 1 ≤ l := by omega
      have hcast : ((l - 1 : ℕ) : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hpos_l] at hcast
      simpa using hcast
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) := by
      nlinarith
    linarith
  have hsqrt_ge : 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
      Real.sqrt (((l / 2 : ℕ) : ℝ) / (n : ℝ)) := by
    have hsq_lhs : (2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) ^ 2 =
        4 * (n : ℝ) ^ (-(2 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_mul (le_of_lt hn_pos),
        ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ _),
        ← Real.rpow_mul (le_of_lt hlogn_pos)]
      norm_num
    have hdiv_eq : (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      calc (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ)
          = (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) / 3 - 1) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(2 : ℝ) / 3) := by norm_num
    have hle_sq : (2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) ^ 2 ≤
        ((l / 2 : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsq_lhs, ← hdiv_eq, le_div_iff₀ hn_pos]
      have hmul : 4 * ((n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ)) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) *
          (n : ℝ) = 4 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) := by
        field_simp [ne_of_gt hn_pos]
      rw [hmul]
      have : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) := by positivity
      linarith
    rw [← Real.sqrt_sq (by positivity :
        0 ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3))]
    exact Real.sqrt_le_sqrt hle_sq
  have hprod_ge : 20 * Real.log (n : ℝ) ≤
      ((R - 2 : ℕ) : ℝ) * Real.sqrt (((l / 2 : ℕ) : ℝ) / (n : ℝ)) := by
    have hmul_id : (10 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) *
        (2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) =
        20 * Real.log (n : ℝ) := by
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      have h2 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) =
          Real.log (n : ℝ) := by
        rw [← Real.rpow_add hlogn_pos]
        norm_num
      calc (10 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) *
            (2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3))
          = 20 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3)) *
              ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) := by ring
        _ = 20 * 1 * Real.log (n : ℝ) := by rw [h1, h2]
        _ = 20 * Real.log (n : ℝ) := by ring
    rw [← hmul_id]
    exact mul_le_mul hR2_ge hsqrt_ge (by positivity) (by positivity)
  have hlog_ub : Real.log (4 * (n : ℝ) ^ 2) < 20 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog4 : Real.log 4 < 4 := by
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith
    push_cast
    linarith
  linarith

/-- **Unconditional Chase Separating-Words Upper Bound**:
there exists a constant `C > 0` such that any two distinct binary words `u, v` of length at most
`m ≥ 2` can be separated by a DFA with at most `C * m^(1/3) * (log₂ m)^3` states. -/
theorem chase_separating_words :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ u v : List Bool,
      u.length ≤ m → v.length ≤ m → u ≠ v →
      (sep u v : ℝ) ≤ C * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3 := by
  let M₀ : ℕ := 10 ^ 24
  let Cprime : ℝ := ((32 ^ 4 + 4 : ℕ) : ℝ)
  let C : ℝ := max ((M₀ + 2 : ℕ) : ℝ) (1000 * Cprime)
  refine ⟨C, by positivity, fun m hm u v hu hv hne => ?_⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 m := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hm_ge2
  have hm13_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hsmall : m < M₀
  · have htriv : sep u v ≤ M₀ + 2 := le_trans (sep_le_length_add_two hne) (by omega)
    have h1 : (sep u v : ℝ) ≤ ((M₀ + 2 : ℕ) : ℝ) := by exact_mod_cast htriv
    have h2 : ((M₀ + 2 : ℕ) : ℝ) ≤ C := le_max_left _ _
    have h3 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.logb 2 m) ^ 3 := one_le_pow₀ hlogb_ge1
      nlinarith
    nlinarith
  by_cases hlen : u.length ≠ v.length
  · have hsep := sep_of_length_ne hm hu hv hlen
    have h1 : Cprime ≤ C := by
      have : 1000 * Cprime ≤ C := le_max_right _ _
      have : 0 ≤ Cprime := by positivity
      linarith
    have h2 : Real.logb 2 m ≤ (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3 := by
      have hpow : Real.logb 2 m ≤ (Real.logb 2 m) ^ 3 := by
        nlinarith [sq_nonneg (Real.logb 2 m - 1)]
      nlinarith
    nlinarith
  push Not at hlen
  set n := u.length
  have hv_len : v.length = n := hlen.symm
  by_cases hn_small : n < M₀
  · have htriv : sep u v ≤ M₀ + 2 := le_trans (sep_le_length_add_two hne) (by omega)
    have h1 : (sep u v : ℝ) ≤ ((M₀ + 2 : ℕ) : ℝ) := by exact_mod_cast htriv
    have h2 : ((M₀ + 2 : ℕ) : ℝ) ≤ C := le_max_left _ _
    have h3 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.logb 2 m) ^ 3 := one_le_pow₀ hlogb_ge1
      nlinarith
    nlinarith
  have hn_ge : M₀ ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 4 ≤ (n : ℝ) := by
      have hexp : Real.exp 4 < 100 := by
        have h2 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
        calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 3 ^ 4 := pow_lt_pow_left₀ h2 (le_of_lt (Real.exp_pos 1)) (by norm_num)
          _ < 100 := by norm_num
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by
        have : 100 ≤ n := le_trans (by norm_num : 100 ≤ M₀) hn_ge
        exact_mod_cast this
      linarith
    have := Real.log_le_log (Real.exp_pos 4) h1
    rwa [Real.log_exp] at this
  let lreal : ℝ := 20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3)
  let l : ℕ := Nat.ceil lreal
  have hn13_ge : (10 ^ 8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ((10 ^ 8 : ℝ) ^ (3 : ℕ)) ≤ (n : ℝ) := by
      have : 10 ^ 24 ≤ n := hn_ge
      have hcast : ((10 ^ 24 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith [show ((10 ^ 8 : ℝ) ^ (3 : ℕ)) = ((10 ^ 24 : ℕ) : ℝ) by norm_num]
    have h2 : (((10 ^ 8 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (((10 ^ 8 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) = (10 ^ 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hlogn43_ge : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hl_ge : 32 ^ 4 ≤ l := by
    have h1 : ((32 ^ 4 : ℕ) : ℝ) ≤ lreal := by
      dsimp [lreal]
      have h32 : ((32 ^ 4 : ℕ) : ℝ) ≤ 20 * (10 ^ 8 : ℝ) := by norm_num
      nlinarith
    exact_mod_cast le_trans h1 (Nat.le_ceil lreal)
  have hl_real_ub : (l : ℝ) ≤ lreal + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have h4l_le_n : 4 * l + 4 ≤ n := by
    have hlog_ub : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        norm_num
      have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have := Real.add_one_le_exp ((n : ℝ) ^ ((1 : ℝ) / 4))
        have hlt : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 4)) := by linarith
        have hpos4 : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
        have := Real.log_le_log hpos4 hlt
        rwa [Real.log_exp] at this
      have hlog4 : Real.log (n : ℝ) = 4 * Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
        conv_lhs => rw [← hpow]
        rw [Real.log_pow]
        norm_num
      linarith
    have hlog43_ub : (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow (by linarith) hlog_ub (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (le_of_lt hn_pos)] at h1
      have h443 : (4 : ℝ) ^ ((4 : ℝ) / 3) ≤ 8 := by
        have hpow3 : ((4 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ (8 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [sq_nonneg ((4 : ℝ) ^ ((4 : ℝ) / 3) - 8),
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) ((4 : ℝ) / 3)]
      have hexp : (1 : ℝ) / 4 * (4 / 3) = 1 / 3 := by norm_num
      rw [hexp] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right h443 (by positivity))
    have hlreal_ub : lreal ≤ 160 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [lreal]
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      calc 20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3)
          ≤ 20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (8 * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hlog43_ub (by positivity)
        _ = 160 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = 160 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hmul]
    have hn_eq : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have h4l_r : 4 * (l : ℝ) + 4 ≤ (n : ℝ) := by
      have h1 : 4 * (l : ℝ) + 4 ≤ 640 * (n : ℝ) ^ ((2 : ℝ) / 3) + 8 := by linarith
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith
    exact_mod_cast h4l_r
  have htarget_bound :
      16 * ((l + 1 : ℕ) : ℝ) * (Cprime * Real.logb 2 m) ≤
        C * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3 := by
    have hlogn_le : Real.log (n : ℝ) ≤ Real.logb 2 m := by
      have hlog2_lt : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      have h1 : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast hu)
      have h2 : Real.log (m : ℝ) ≤ Real.logb 2 m := by
        rw [Real.logb, le_div_iff₀ hlog2_pos]
        have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
        nlinarith
      exact le_trans h1 h2
    have hlog43_le : (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Real.logb 2 m) ^ 2 := by
      have h1 : (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Real.logb 2 m) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (by linarith) hlogn_le (by norm_num)
      have h2 : (Real.logb 2 m) ^ ((4 : ℝ) / 3) ≤ (Real.logb 2 m) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlogb_ge1 (by norm_num)
      rw [show (Real.logb 2 m) ^ (2 : ℝ) = (Real.logb 2 m) ^ 2 by norm_cast] at h2
      exact le_trans h1 h2
    have hn13_le_m13 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)
    have hl1_ub : ((l + 1 : ℕ) : ℝ) ≤ 22 * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 2 := by
      push_cast
      have h1 : lreal ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 2 := by
        dsimp [lreal]
        calc 20 * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3)
            ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) := by
              nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ Real.log (n : ℝ)) ((4 : ℝ) / 3)]
          _ ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog43_le (by positivity)
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 2 := by
        have : (1 : ℝ) ≤ (Real.logb 2 m) ^ 2 := one_le_pow₀ hlogb_ge1
        nlinarith
      linarith
    have hC_ge : 352 * Cprime ≤ C := by
      have h1000 : 1000 * Cprime ≤ C := le_max_right _ _
      have : 0 < Cprime := by positivity
      linarith
    calc 16 * ((l + 1 : ℕ) : ℝ) * (Cprime * Real.logb 2 m)
        ≤ 16 * (22 * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 2) *
            (Cprime * Real.logb 2 m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hl1_ub (by norm_num)) (by positivity)
      _ = (352 * Cprime) * ((m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3) := by ring
      _ ≤ C * ((m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 m) ^ 3 := by ring
  by_cases hpref_ne : u.take (2 * l) ≠ v.take (2 * l)
  · have hsep := sep_le_of_prefix_ne (d := 2 * l) (by omega) hpref_ne
    have h1 : (sep u v : ℝ) ≤ 16 * ((l + 1 : ℕ) : ℝ) * (Cprime * Real.logb 2 m) := by
      have hcast : (sep u v : ℝ) ≤ (2 * l + 2 : ℕ) := by exact_mod_cast hsep
      have hC1 : (1 : ℝ) ≤ Cprime * Real.logb 2 m := by
        have : (1 : ℝ) ≤ Cprime := by dsimp [Cprime]; norm_num
        nlinarith
      push_cast at hcast ⊢
      nlinarith
    exact le_trans h1 htarget_bound
  push Not at hpref_ne
  by_cases hsuf_ne : u.drop (u.length - 2 * l) ≠ v.drop (v.length - 2 * l)
  · have hsep := sep_le_of_suffix_ne (d := 2 * l) (by omega) hsuf_ne
    have h1 : (sep u v : ℝ) ≤ 16 * ((l + 1 : ℕ) : ℝ) * (Cprime * Real.logb 2 m) := by
      have hcast : (sep u v : ℝ) ≤ (2 * l + 1 : ℕ) := by exact_mod_cast hsep
      have hC1 : (1 : ℝ) ≤ Cprime * Real.logb 2 m := by
        have : (1 : ℝ) ≤ Cprime := by dsimp [Cprime]; norm_num
        nlinarith
      push_cast at hcast ⊢
      nlinarith
    exact le_trans h1 htarget_bound
  push Not at hsuf_ne
  have hex_diff : ∃ i, ∃ (hi : i < n), u[i]'(by omega) ≠ v[i]'(by omega) := by
    by_contra hall
    push Not at hall
    apply hne
    exact List.ext_getElem (by omega) fun i hi1 hi2 => hall i (by omega)
  classical
  let i := Nat.find hex_diff
  obtain ⟨hi_lt, hdiff⟩ := Nat.find_spec hex_diff
  have hpref : ∀ j (hj : j < i), u[j]'(by omega) = v[j]'(by omega) := by
    intro j hj
    by_contra hneq
    exact Nat.find_min hex_diff hj ⟨by omega, hneq⟩
  have hi_lo : 2 * l ≤ i := by
    by_contra hlt
    apply hdiff
    have h1 : (u.take (2 * l))[i]'(by rw [List.length_take_of_le (by omega)]; omega) =
        u[i]'(by omega) := List.getElem_take
    have h2 : (v.take (2 * l))[i]'(by rw [List.length_take_of_le (by omega)]; omega) =
        v[i]'(by omega) := List.getElem_take
    rw [← h1, ← h2]
    simp [hpref_ne]
  have hi_hi : i + 2 * l ≤ n := by
    by_contra hgt
    apply hdiff
    have hidx : n - 2 * l + (i - (n - 2 * l)) = i := by omega
    have h1 : (u.drop (n - 2 * l))[i - (n - 2 * l)]'(by rw [List.length_drop]; omega) =
        u[i]'(by omega) := by
      rw [List.getElem_drop]
      congr 1
    have h2 : (v.drop (n - 2 * l))[i - (n - 2 * l)]'(by rw [List.length_drop]; omega) =
        v[i]'(by omega) := by
      rw [List.getElem_drop]
      congr 1
    have hsuf_eq : u.drop (n - 2 * l) = v.drop (n - 2 * l) := by
      simpa [n, hv_len] using hsuf_ne
    rw [← h1, ← h2]
    simp [hsuf_eq]
  obtain ⟨w, hw_len_or, hap_w, pos, hpos_le, hpos_dist⟩ :=
    exists_aperiodic_distinguishing_subword rfl hv_len (by omega) hi_lo hi_hi hpref hdiff
  let L := w.length
  have hL_lo : l ≤ L := by rcases hw_len_or with h | h <;> omega
  have hL_hi : L ≤ l + 1 := by rcases hw_len_or with h | h <;> omega
  by_cases hmod_ne : ∃ q, L ≤ q ∧ q ≤ 8 * L ∧ ∃ r < q,
      alignedOccCount w u q r ≠ alignedOccCount w v q r
  · obtain ⟨q, hq_lo, hq_hi, r, hr, hne_cnt⟩ := hmod_ne
    have hsep := sep_le_of_alignedOccCount_ne hm hu hv (by omega) hq_lo hr hne_cnt
    have hq_le : (q : ℝ) ≤ 8 * ((l + 1 : ℕ) : ℝ) := by
      have : q ≤ 8 * (l + 1) := by omega
      exact_mod_cast this
    have h1 : 2 * (q : ℝ) * (Cprime * Real.logb 2 m) ≤
        16 * ((l + 1 : ℕ) : ℝ) * (Cprime * Real.logb 2 m) := by
      have : 0 ≤ Cprime * Real.logb 2 m := by positivity
      nlinarith
    exact le_trans hsep (le_trans h1 htarget_bound)
  push Not at hmod_ne
  exact False.elim (chase_aligned_counts_contradiction rfl hv_len hn_ge hl_ge h4l_le_n
    (Nat.le_ceil lreal) hL_lo hap_w hpos_le hpos_dist hmod_ne)

end MainChaseTheorem

end Papers.arxiv_2608_28385
