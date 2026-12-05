module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "A proof of Spence's formula
   using the reciprocity law for Dedekind sums", arXiv:2601.21034 (Spence_proof_Arxiv.tex,
   2026-01-28), https://arxiv.org/abs/2601.21034. Original paper copyright (c) 2026 Steven Brown,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied.
   See README.md. -/

public import Papers.arxiv_2601_21034.BasicProperties
public import Papers.arxiv_2601_21034.DelangeSum
public import Papers.arxiv_2601_21034.RadicalAndCounting

/-!
# Proof of Spence's Formula via Dedekind Sum Reciprocity

This module formalizes the derivation of Spence's formula for the weighted sum of reduced residues
from Steven Brown's paper *"A proof of Spence's formula using the reciprocity law for Dedekind
sums"* (`arXiv:2601.21034v1`, `Spence_proof_Arxiv.tex`, 2026-01-28) inside
`namespace Papers.arxiv_2601_21034`:

- Repaired linear relation `sum_coprimeResidues_thetaSum_mul` and reduced-residue polynomial sums
  `sum_coprimeResidues_one` and `sum_coprimeResidues_sq`.
- Reduction of $\sum_{a \in \mathbb{U}(n)} \nu_n(a) a$ to Dedekind sums
  (`sum_coprimeResidues_nuSum_mul`) and closed-form evaluation of $S(n)$ via Dedekind's
  reciprocity law (`spenceDedekindSum_eq`).
- Spence's formula over `ℚ` (`spence_formula`), over `ℝ` (`spence_formula_real`), with an explicit
  squarefree kernel (`spence_formula_of_squarefree_kernel`), for an arbitrary strictly increasing
  enumeration (`spence_formula_of_strictMono`), and concrete evaluations at `2`, `3`, `4`, `6`,
  and `12`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_21034

open Finset
open UniqueFactorizationMonoid (radical)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega

/-! ### Linear identity for $\theta_n(a) a$ and polynomial sums over $\mathbb{U}(n)$ -/

/-- Repaired linear identity relating $\sum_{a \in \mathbb{U}(n)} \theta_n(a) a$,
$\sum_{a \in \mathbb{U}(n)} a^2$, and $\sum_{a \in \mathbb{U}(n)} \nu_n(a) a$ for `1 ≤ n`. -/
theorem sum_coprimeResidues_thetaSum_mul {n : ℕ} (hn : 1 ≤ n) :
    ∑ a ∈ coprimeResidues n, thetaSum n (a : ℝ) * (a : ℝ) =
      ((n.totient : ℝ) / (n : ℝ)) * (∑ a ∈ coprimeResidues n, (a : ℝ) ^ 2) -
        ∑ a ∈ coprimeResidues n, nuSum n (a : ℝ) * (a : ℝ) := by
  have hterm : ∀ a ∈ coprimeResidues n,
      thetaSum n (a : ℝ) * (a : ℝ) =
        ((n.totient : ℝ) / (n : ℝ)) * (a : ℝ) ^ 2 - nuSum n (a : ℝ) * (a : ℝ) := by
    intro a _
    have htn := thetaSum_add_nuSum hn (a : ℝ)
    have htheta : thetaSum n (a : ℝ) = (a : ℝ) * (n.totient : ℝ) / (n : ℝ) - nuSum n (a : ℝ) := by
      linarith
    rw [htheta]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Sum of reduced residues: $\sum_{a \in \mathbb{U}(n)} a = \frac{n \varphi(n)}{2}$
for `1 < n`. -/
theorem sum_coprimeResidues_one {n : ℕ} (hn : 1 < n) :
    ∑ a ∈ coprimeResidues n, (a : ℚ) = (n : ℚ) * (n.totient : ℚ) / 2 := by
  have hflip : ∑ a ∈ coprimeResidues n, (a : ℚ) =
      ∑ a ∈ coprimeResidues n, ((n : ℚ) - (a : ℚ)) := by
    conv_lhs => rw [← sum_coprimeResidues_sub hn (fun a ↦ (a : ℚ))]
    exact Finset.sum_congr rfl fun a ha ↦ Nat.cast_sub (mem_coprimeResidues.mp ha).2.1
  have hconst : ∑ a ∈ coprimeResidues n, ((a : ℚ) + ((n : ℚ) - (a : ℚ))) =
      ∑ _ ∈ coprimeResidues n, (n : ℚ) := Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : 2 * ∑ a ∈ coprimeResidues n, (a : ℚ) = (n : ℚ) * (n.totient : ℚ) := by
    rw [two_mul]
    nth_rw 2 [hflip]
    rw [← Finset.sum_add_distrib, hconst, Finset.sum_const, card_coprimeResidues, nsmul_eq_mul,
      mul_comm]
  linarith

private lemma sum_Icc_sq_rat (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℚ) ^ 2 =
      (K : ℚ) * ((K : ℚ) + 1) * (2 * (K : ℚ) + 1) / 6 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- Sum of squares of reduced residues: for `1 < n`,
$\sum_{a \in \mathbb{U}(n)} a^2 = \frac{\varphi(n)}{6}\bigl(2 n^2 +$
$\mathrm{radical}(n) (-1)^{\omega(\mathrm{radical}(n))}\bigr)$. -/
theorem sum_coprimeResidues_sq {n : ℕ} (hn : 1 < n) :
    ∑ a ∈ coprimeResidues n, (a : ℚ) ^ 2 =
      (n.totient : ℚ) / 6 *
        (2 * (n : ℚ) ^ 2 + ((radical n : ℕ) : ℚ) * (-1 : ℚ) ^ (ω (radical n))) := by
  rw [sum_coprimeResidues_eq_rat hn.le (fun a ↦ (a : ℚ) ^ 2)]
  have hterm : ∀ d ∈ n.divisors,
      (μ d : ℚ) * ∑ k ∈ Finset.Icc 1 (n / d), ((d * k : ℕ) : ℚ) ^ 2 =
        ((n : ℚ) ^ 3 / 3) * ((μ d : ℚ) / (d : ℚ)) + ((n : ℚ) ^ 2 / 2) * (μ d : ℚ) +
          ((n : ℚ) / 6) * ((μ d : ℚ) * (d : ℚ)) := by
    intro d hd
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hmul : ∑ k ∈ Finset.Icc 1 (n / d), ((d * k : ℕ) : ℚ) ^ 2 =
        (d : ℚ) ^ 2 * ∑ k ∈ Finset.Icc 1 (n / d), (k : ℚ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have hnd : ((n / d : ℕ) : ℚ) = (n : ℚ) / (d : ℚ) := by
      rw [eq_div_iff hdQ, mul_comm]
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [hmul, sum_Icc_sq_rat, hnd]
    field_simp [hdQ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_divisors_moebius_div_eq_totient_div hn.le, sum_divisors_moebius_eq_zero hn,
    sum_divisors_moebius_mul hn.le]
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmQ : ((radical n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.radical_pos n).ne'
  have hphi_m : ((radical n).totient : ℚ) =
      (n.totient : ℚ) * ((radical n : ℕ) : ℚ) / (n : ℚ) := by
    have hratio := totient_div_radical hn.le
    rw [div_eq_div_iff hmQ hnQ] at hratio
    rw [eq_div_iff hnQ]
    exact hratio
  rw [hphi_m]
  field_simp [hnQ]
  ring

/-! ### Reduction of $\sum \nu_n(a) a$ to Dedekind sums and evaluation of $S(n)$ -/

private lemma nuSum_eq_periodicBernoulli_sum {n : ℕ} (hn : 1 < n) {a : ℕ}
    (ha : a ∈ coprimeResidues n) :
    nuSum n (a : ℝ) = -(1 / 2 : ℝ) +
      ∑ d ∈ n.divisors, (μ d : ℝ) * Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) := by
  have ha_cop : a.Coprime n := (mem_coprimeResidues.mp ha).2.2
  have h1_mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hterm : ∀ d ∈ n.divisors,
      (μ d : ℝ) * Int.fract ((a : ℝ) / (d : ℝ)) =
        (μ d : ℝ) * (Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) + 1 / 2) -
          (if d = 1 then (1 / 2 : ℝ) else 0) := by
    intro d hd
    rcases eq_or_ne d 1 with rfl | hd1
    · simp
    · have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_gt : 1 < d := lt_of_le_of_ne (Nat.pos_of_mem_divisors hd) (Ne.symm hd1)
      have hnot_dvd : ¬ d ∣ a := fun hda ↦ by
        have := Nat.le_of_dvd Nat.zero_lt_one (ha_cop ▸ Nat.dvd_gcd hda hd_dvd); omega
      have hfr_ne : Int.fract ((a : ℝ) / (d : ℝ)) ≠ 0 := by
        intro hfr0
        obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hfr0
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkZ : k * (d : ℤ) = (a : ℤ) := by
          exact_mod_cast (by rw [hk, div_mul_cancel₀ _ hdR] : (k : ℝ) * (d : ℝ) = (a : ℝ))
        exact hnot_dvd (Int.natCast_dvd_natCast.mp ⟨k, hkZ.symm.trans (mul_comm k (d : ℤ))⟩)
      rw [Real.periodicBernoulli_of_fract_ne_zero 1 hfr_ne, bernoulliFun_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hd1)]
      ring
  have hmu0 : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
    exact_mod_cast sum_divisors_moebius_eq_zero hn
  rw [nuSum_def, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' n.divisors 1 (fun _ ↦ (1 / 2 : ℝ)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1_mem))]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hmu0, zero_mul, add_zero]
  ring

private lemma sum_coprimeResidues_periodicBernoulli_prod {n d₁ : ℕ} (hn : 1 < n)
    (hd₁ : d₁ ∈ n.divisors) :
    ∑ a ∈ coprimeResidues n,
      Real.periodicBernoulli 1 ((a : ℝ) / (n : ℝ)) *
        Real.periodicBernoulli 1 ((a : ℝ) / (d₁ : ℝ)) =
      ∑ d₂ ∈ n.divisors, (μ d₂ : ℝ) *
        (GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) : ℝ) := by
  rw [sum_coprimeResidues_eq_real hn.le (fun x ↦
    Real.periodicBernoulli 1 ((x : ℝ) / (n : ℝ)) *
      Real.periodicBernoulli 1 ((x : ℝ) / (d₁ : ℝ)))]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  congr 1
  have hd₂_dvd : d₂ ∣ n := Nat.dvd_of_mem_divisors hd₂
  have hnd₂_pos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₂_dvd)
    (Nat.pos_of_mem_divisors hd₂)
  rw [cast_dedekindSum_eq_sum_Icc hnd₂_pos ((n / d₁ : ℕ) : ℤ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd₁R : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd₁).ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd₂R0 : ((n / d₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnd₂_pos.ne'
  have hnd₁R : ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁)
  have hnd₂R : ((n / d₂ : ℕ) : ℝ) * (d₂ : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd₂_dvd
  have harg1 : ((d₂ * k : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) / ((n / d₂ : ℕ) : ℝ) := by
    push_cast; field_simp [hnR, hnd₂R0]; linear_combination (k : ℝ) * hnd₂R
  have harg2 : ((d₂ * k : ℕ) : ℝ) / (d₁ : ℝ) =
      (k : ℝ) * (((n / d₁ : ℕ) : ℤ) : ℝ) / ((n / d₂ : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Int.cast_natCast]; field_simp [hd₁R, hnd₂R0]
    linear_combination (k : ℝ) * hnd₂R - (k : ℝ) * hnd₁R
  rw [harg1, harg2, mul_comm]

/-- Reduction of $\sum_{a \in \mathbb{U}(n)} \nu_n(a) a$ to Dedekind sums: for `1 < n`,
$\sum_{a \in \mathbb{U}(n)} \nu_n(a) a = -\frac{n \varphi(n)}{4} +$
$n \sum_{d_1 \mid n} \sum_{d_2 \mid n} \mu(d_1)\mu(d_2) s(n/d_1, n/d_2)$. -/
theorem sum_coprimeResidues_nuSum_mul {n : ℕ} (hn : 1 < n) :
    ∑ a ∈ coprimeResidues n, nuSum n (a : ℝ) * (a : ℝ) =
      -((n : ℝ) * (n.totient : ℝ) / 4) +
        (n : ℝ) * ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
          (μ d₁ : ℝ) * (μ d₂ : ℝ) *
            (GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) : ℝ) := by
  have ha1 : ∑ a ∈ coprimeResidues n, (a : ℝ) = (n : ℝ) * (n.totient : ℝ) / 2 := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (sum_coprimeResidues_one hn)
    push_cast at h
    exact h
  have hsum_nu : ∑ a ∈ coprimeResidues n, nuSum n (a : ℝ) * (a : ℝ) =
      -((n : ℝ) * (n.totient : ℝ) / 4) +
        ∑ d ∈ n.divisors, (μ d : ℝ) *
          ∑ a ∈ coprimeResidues n, (a : ℝ) * Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) := by
    have hrew : ∀ a ∈ coprimeResidues n, nuSum n (a : ℝ) * (a : ℝ) =
        -(1 / 2 : ℝ) * (a : ℝ) +
          ∑ d ∈ n.divisors,
            (μ d : ℝ) * ((a : ℝ) * Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ))) := fun a ha ↦ by
      rw [nuSum_eq_periodicBernoulli_sum hn ha, add_mul, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun d _ ↦ by ring)
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ha1]
    simp_rw [← Finset.mul_sum]
    ring
  have ha_pb : ∀ d ∈ n.divisors,
      ∑ a ∈ coprimeResidues n, (a : ℝ) * Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) =
        (n : ℝ) * ∑ a ∈ coprimeResidues n,
          Real.periodicBernoulli 1 ((a : ℝ) / (n : ℝ)) *
            Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) := by
    intro d hd
    have ha_rep : ∀ a ∈ coprimeResidues n,
        (a : ℝ) = (n : ℝ) * (Real.periodicBernoulli 1 ((a : ℝ) / (n : ℝ)) + 1 / 2) := by
      intro a ha
      rw [coprimeResidues_eq_filter_Ioo hn, Finset.mem_filter, Finset.mem_Ioo] at ha
      have hnPos : 0 < n := Nat.zero_lt_one.trans hn
      have hpos : 0 < (a : ℝ) / (n : ℝ) :=
        _root_.div_pos (Nat.cast_pos.mpr ha.1.1) (Nat.cast_pos.mpr hnPos)
      have hlt : (a : ℝ) / (n : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr hnPos)).mpr (Nat.cast_lt.mpr ha.1.2)
      have hfr : Int.fract ((a : ℝ) / (n : ℝ)) = (a : ℝ) / (n : ℝ) :=
        Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩
      have hfr_ne : Int.fract ((a : ℝ) / (n : ℝ)) ≠ 0 := by rw [hfr]; exact hpos.ne'
      rw [Real.periodicBernoulli_of_fract_ne_zero 1 hfr_ne, bernoulliFun_one, hfr]
      field_simp [Nat.cast_ne_zero.mpr hnPos.ne']; ring
    have hsplit : ∀ a ∈ coprimeResidues n,
        (a : ℝ) * Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) =
          (n : ℝ) * (Real.periodicBernoulli 1 ((a : ℝ) / (n : ℝ)) *
              Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ))) +
            ((n : ℝ) / 2) * Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) := fun a ha ↦ by
      nth_rw 1 [ha_rep a ha]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_coprimeResidues_periodicBernoulli_div hn (Nat.dvd_of_mem_divisors hd),
      mul_zero, add_zero]
  rw [hsum_nu]
  refine congrArg (fun x : ℝ ↦ -((n : ℝ) * (n.totient : ℝ) / 4) + x) ?_
  rw [Finset.mul_sum n.divisors _ (n : ℝ)]
  refine Finset.sum_congr (M := ℝ) rfl fun d₁ hd₁ ↦ ?_
  rw [ha_pb d₁ hd₁, sum_coprimeResidues_periodicBernoulli_prod hn hd₁, ← mul_assoc,
    Finset.mul_sum n.divisors _ ((μ d₁ : ℝ) * (n : ℝ)), Finset.mul_sum n.divisors _ (n : ℝ)]
  exact Finset.sum_congr rfl fun d₂ _ ↦ by ring

private lemma dedekindSum_div_reciprocity_term {n d₁ d₂ : ℕ} (hn : 1 < n)
    (hd₁ : d₁ ∈ n.divisors) (hd₂ : d₂ ∈ n.divisors) :
    (μ d₁ : ℚ) * (μ d₂ : ℚ) *
      (GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) +
        GaussSum.dedekindSum ((n / d₂ : ℕ) : ℤ) ((n / d₁ : ℕ) : ℤ)) =
    (μ d₁ : ℚ) * (μ d₂ : ℚ) * (-1 / 4 : ℚ) +
      (1 / 12 : ℚ) * ((μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₂ : ℚ) / (d₁ : ℚ))) +
      (1 / 12 : ℚ) * ((μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁ : ℚ) / (d₂ : ℚ))) +
      (1 / 12 : ℚ) * ((μ d₁ : ℚ) * (μ d₂ : ℚ) *
        ((d₁ : ℚ) * (d₂ : ℚ) / (n : ℚ) ^ 2) * (((n / d₁).gcd (n / d₂) : ℚ) ^ 2)) := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₁_dvd : d₁ ∣ n := Nat.dvd_of_mem_divisors hd₁
  have hd₂_dvd : d₂ ∣ n := Nat.dvd_of_mem_divisors hd₂
  have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
  have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
  have ha_pos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁_dvd) hd₁_pos
  have hc_pos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₂_dvd) hd₂_pos
  set d := (n / d₁).gcd (n / d₂)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (n / d₂) ha_pos
  have hda : d ∣ n / d₁ := Nat.gcd_dvd_left _ _
  have hdc : d ∣ n / d₂ := Nat.gcd_dvd_right _ _
  set a' := (n / d₁) / d
  set c' := (n / d₂) / d
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha_pos hda) hd_pos
  have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc_pos hdc) hd_pos
  have ha'_mul : a' * d = n / d₁ := Nat.div_mul_cancel hda
  have hc'_mul : c' * d = n / d₂ := Nat.div_mul_cancel hdc
  have hs1 : GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) =
      GaussSum.dedekindSum (a' : ℤ) (c' : ℤ) := by
    have h1 := dedekindSum_mul_pos (a' : ℤ) hc'_pos hd_pos
    rwa [← Nat.cast_mul, ha'_mul, hc'_mul] at h1
  have hs2 : GaussSum.dedekindSum ((n / d₂ : ℕ) : ℤ) ((n / d₁ : ℕ) : ℤ) =
      GaussSum.dedekindSum (c' : ℤ) (a' : ℤ) := by
    have h2 := dedekindSum_mul_pos (c' : ℤ) ha'_pos hd_pos
    rwa [← Nat.cast_mul, hc'_mul, ha'_mul] at h2
  rw [hs1, hs2, GaussSum.dedekindSum_reciprocity ha'_pos hc'_pos
    (Nat.coprime_div_gcd_div_gcd hd_pos)]
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd₁Q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
  have hd₂Q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
  have ha'_n : (a' : ℚ) * (d : ℚ) * (d₁ : ℚ) = (n : ℚ) := by
    exact_mod_cast (by rw [ha'_mul, Nat.div_mul_cancel hd₁_dvd] : a' * d * d₁ = n)
  have hc'_n : (c' : ℚ) * (d : ℚ) * (d₂ : ℚ) = (n : ℚ) := by
    exact_mod_cast (by rw [hc'_mul, Nat.div_mul_cancel hd₂_dvd] : c' * d * d₂ = n)
  have ha_eq : (a' : ℚ) = (n : ℚ) / ((d : ℚ) * (d₁ : ℚ)) := by field_simp [hdQ, hd₁Q]; exact ha'_n
  have hc_eq : (c' : ℚ) = (n : ℚ) / ((d : ℚ) * (d₂ : ℚ)) := by field_simp [hdQ, hd₂Q]; exact hc'_n
  rw [ha_eq, hc_eq]
  field_simp [hnQ, hdQ, hd₁Q, hd₂Q]
  ring

/-- Evaluation of the auxiliary Dedekind double sum via Dedekind's reciprocity law: for `1 < n`,
$S(n) = \frac{\varphi(n)}{24}\bigl(2 (-1)^{\omega(\mathrm{radical}(n))}$
$\varphi(\mathrm{radical}(n)) + 2^{\omega(n)}\bigr)$. -/
theorem spenceDedekindSum_eq {n : ℕ} (hn : 1 < n) :
    spenceDedekindSum n =
      (n.totient : ℚ) / 24 *
        (2 * (-1 : ℚ) ^ (ω (radical n)) * ((radical n).totient : ℚ) + (2 : ℚ) ^ (ω n)) := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hswap : ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
        (μ d₁ : ℚ) * (μ d₂ : ℚ) *
          GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) =
      ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
        (μ d₁ : ℚ) * (μ d₂ : ℚ) *
          GaussSum.dedekindSum ((n / d₂ : ℕ) : ℤ) ((n / d₁ : ℕ) : ℤ) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ by ring
  have hsym : 2 * spenceDedekindSum n =
      (n : ℚ) * ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
        (μ d₁ : ℚ) * (μ d₂ : ℚ) *
          (GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) +
            GaussSum.dedekindSum ((n / d₂ : ℕ) : ℤ) ((n / d₁ : ℕ) : ℤ)) := by
    rw [spenceDedekindSum_def, ← mul_assoc, mul_comm (2 : ℚ) (n : ℚ), mul_assoc, two_mul]
    nth_rw 2 [hswap]
    simp_rw [← Finset.sum_add_distrib, mul_add]
  have hsum_0 : ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      (μ d₁ : ℚ) * (μ d₂ : ℚ) * (-1 / 4 : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_divisors_moebius_eq_zero hn,
      zero_mul, mul_zero]
  have hsum_12 : ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₂ : ℚ) / (d₁ : ℚ)) =
      ((n.totient : ℚ) / (n : ℚ)) * (-1 : ℚ) ^ (ω (radical n)) * ((radical n).totient : ℚ) := by
    have hprod : ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
        (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₂ : ℚ) / (d₁ : ℚ)) =
        (∑ d₁ ∈ n.divisors, (μ d₁ : ℚ) / (d₁ : ℚ)) *
          (∑ d₂ ∈ n.divisors, (μ d₂ : ℚ) * (d₂ : ℚ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
    rw [hprod, sum_divisors_moebius_div_eq_totient_div hn.le, sum_divisors_moebius_mul hn.le]
    ring
  have hsum_21 : ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁ : ℚ) / (d₂ : ℚ)) =
      ((n.totient : ℚ) / (n : ℚ)) * (-1 : ℚ) ^ (ω (radical n)) * ((radical n).totient : ℚ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_).trans hsum_12
    ring
  have hsum_full : ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      (μ d₁ : ℚ) * (μ d₂ : ℚ) *
        (GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) +
          GaussSum.dedekindSum ((n / d₂ : ℕ) : ℤ) ((n / d₁ : ℕ) : ℤ)) =
      (1 / 6 : ℚ) * (((n.totient : ℚ) / (n : ℚ)) * (-1 : ℚ) ^ (ω (radical n)) *
          ((radical n).totient : ℚ)) +
        (1 / 12 : ℚ) * ((2 : ℚ) ^ (ω n) * (n.totient : ℚ) / (n : ℚ)) := by
    rw [Finset.sum_congr rfl fun d₁ hd₁ ↦
      Finset.sum_congr rfl fun d₂ hd₂ ↦ dedekindSum_div_reciprocity_term hn hd₁ hd₂]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_0, hsum_12, hsum_21, sum_divisors_moebius_mul_gcd_div_sq hn]
    ring
  apply mul_left_cancel₀ (two_ne_zero' ℚ)
  rw [hsym, hsum_full]
  field_simp [hnQ]
  ring

/-! ### Main Theorem (Spence's formula) and generalizations -/

/-- Spence's formula over `ℚ`: for any integer `n > 1`, with `m = radical n` the product of the
distinct prime factors of `n` and `0 < a₁ < ⋯ < a_{φ(n)} < n` (`coprimeSeq n`),
$\sum_{j=1}^{\varphi(n)} j a_j = \frac{\varphi(n)}{24}\bigl(8 n \varphi(n) + 6 n +$
$2 \varphi(m) (-1)^{\omega(m)} - 2^{\omega(m)}\bigr)$. -/
theorem spence_formula {n : ℕ} (hn : 1 < n) :
    let m := radical n
    ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq n j : ℚ) =
      (n.totient : ℚ) / 24 *
        (8 * (n : ℚ) * (n.totient : ℚ) + 6 * (n : ℚ) +
          2 * (m.totient : ℚ) * (-1 : ℚ) ^ (ω m) - (2 : ℚ) ^ (ω m)) := by
  intro m
  apply Rat.cast_injective (α := ℝ)
  have h12 := sum_coprimeSeq_mul_eq_sum_coprimeResidues_thetaSum hn.le
  have h13 := sum_coprimeResidues_thetaSum_mul hn.le
  have h14 := congrArg (Rat.cast : ℚ → ℝ) (sum_coprimeResidues_sq hn)
  have h15 := sum_coprimeResidues_nuSum_mul hn
  have h16 := congrArg (Rat.cast : ℚ → ℝ) (spenceDedekindSum_eq hn)
  rw [spenceDedekindSum_def] at h16
  simp only [Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast,
    Rat.cast_intCast] at h14 h16 ⊢
  have hmain : ∑ j : Fin n.totient, (((j : ℕ) : ℝ) + 1) * (coprimeSeq n j : ℝ) =
      ((n.totient : ℝ) / (n : ℝ)) * (∑ a ∈ coprimeResidues n, (a : ℝ) ^ 2) +
        ((n : ℝ) * (n.totient : ℝ) / 4) -
        ((n : ℝ) * ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
          (μ d₁ : ℝ) * (μ d₂ : ℝ) *
            (GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) : ℝ)) := by
    rw [h12, h13, h15]; ring
  rw [hmain, h14, h16]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.radical_pos n).ne'
  have hphi_m : (m.totient : ℝ) = (n.totient : ℝ) * (m : ℝ) / (n : ℝ) := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (totient_div_radical hn.le)
    push_cast at h
    rw [div_eq_div_iff hmR hnR] at h
    rw [eq_div_iff hnR]
    exact h
  change _ = (n.totient : ℝ) / 24 *
      (8 * (n : ℝ) * (n.totient : ℝ) + 6 * (n : ℝ) +
        2 * (m.totient : ℝ) * (-1 : ℝ) ^ (ω m) - (2 : ℝ) ^ (ω m))
  rw [omega_radical n, hphi_m]
  field_simp [hnR]
  ring

/-- Real-valued version of Spence's formula for `1 < n`. -/
theorem spence_formula_real {n : ℕ} (hn : 1 < n) :
    let m := radical n
    ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℝ) * (coprimeSeq n j : ℝ) =
      (n.totient : ℝ) / 24 *
        (8 * (n : ℝ) * (n.totient : ℝ) + 6 * (n : ℝ) +
          2 * (m.totient : ℝ) * (-1 : ℝ) ^ (ω m) - (2 : ℝ) ^ (ω m)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (spence_formula hn)
  push_cast at h
  exact h

/-- Spence's formula stated with an explicit squarefree kernel `m` having the same prime factors
as `n`. -/
theorem spence_formula_of_squarefree_kernel {n m : ℕ} (hn : 1 < n)
    (hm_sq : Squarefree m) (hm_pf : m.primeFactors = n.primeFactors) :
    ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq n j : ℚ) =
      (n.totient : ℚ) / 24 *
        (8 * (n : ℚ) * (n.totient : ℚ) + 6 * (n : ℚ) +
          2 * (m.totient : ℚ) * (-1 : ℚ) ^ (ω m) - (2 : ℚ) ^ (ω m)) := by
  have hm : m = radical n := eq_radical_of_squarefree_of_primeFactors hm_sq hm_pf
  simpa [hm] using spence_formula hn

/-- Spence's formula for an arbitrary strictly increasing enumeration `a : Fin n.totient → ℕ` of
the reduced residues modulo `n > 1`. -/
theorem spence_formula_of_strictMono {n : ℕ} (hn : 1 < n)
    (a : Fin n.totient → ℕ) (ha_mono : StrictMono a)
    (ha_pos : ∀ j, 0 < a j) (ha_lt : ∀ j, a j < n) (ha_cop : ∀ j, (a j).Coprime n) :
    let m := radical n
    ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℚ) * (a j : ℚ) =
      (n.totient : ℚ) / 24 *
        (8 * (n : ℚ) * (n.totient : ℚ) + 6 * (n : ℚ) +
          2 * (m.totient : ℚ) * (-1 : ℚ) ^ (ω m) - (2 : ℚ) ^ (ω m)) := by
  have ha_eq : a = coprimeSeq n := Finset.orderEmbOfFin_unique (card_coprimeResidues n)
    (fun j ↦ mem_coprimeResidues.mpr ⟨ha_pos j, (ha_lt j).le, ha_cop j⟩) ha_mono
  simpa [ha_eq] using spence_formula hn

/-- Spence's formula over `ℚ` with both an arbitrary squarefree kernel `m` (`Squarefree m` and
`m.primeFactors = n.primeFactors`) and an arbitrary strictly increasing enumeration `a` of the
reduced residues modulo `n > 1`. -/
theorem spence_formula_general {n m : ℕ} (hn : 1 < n)
    (hm_sq : Squarefree m) (hm_pf : m.primeFactors = n.primeFactors)
    (a : Fin n.totient → ℕ) (ha_mono : StrictMono a)
    (ha_pos : ∀ j, 0 < a j) (ha_lt : ∀ j, a j < n) (ha_cop : ∀ j, (a j).Coprime n) :
    ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℚ) * (a j : ℚ) =
      (n.totient : ℚ) / 24 *
        (8 * (n : ℚ) * (n.totient : ℚ) + 6 * (n : ℚ) +
          2 * (m.totient : ℚ) * (-1 : ℚ) ^ (ω m) - (2 : ℚ) ^ (ω m)) := by
  have hm : m = radical n := eq_radical_of_squarefree_of_primeFactors hm_sq hm_pf
  simpa [hm] using spence_formula_of_strictMono hn a ha_mono ha_pos ha_lt ha_cop

/-- Spence's formula over `ℝ` with both an arbitrary squarefree kernel `m` and an arbitrary
strictly increasing enumeration `a` of the reduced residues modulo `n > 1`. -/
theorem spence_formula_general_real {n m : ℕ} (hn : 1 < n)
    (hm_sq : Squarefree m) (hm_pf : m.primeFactors = n.primeFactors)
    (a : Fin n.totient → ℕ) (ha_mono : StrictMono a)
    (ha_pos : ∀ j, 0 < a j) (ha_lt : ∀ j, a j < n) (ha_cop : ∀ j, (a j).Coprime n) :
    ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℝ) * (a j : ℝ) =
      (n.totient : ℝ) / 24 *
        (8 * (n : ℝ) * (n.totient : ℝ) + 6 * (n : ℝ) +
          2 * (m.totient : ℝ) * (-1 : ℝ) ^ (ω m) - (2 : ℝ) ^ (ω m)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ)
    (spence_formula_general hn hm_sq hm_pf a ha_mono ha_pos ha_lt ha_cop)
  push_cast at h
  exact h

/-! ### Concrete benchmark evaluations (`n = 2, 3, 4, 6, 12`) -/

private lemma spence_formula_eval_aux {n : ℕ} (phi rad om phirad : ℕ) {val : ℚ}
    (hphi : n.totient = phi) (hrad : radical n = rad)
    (homega : ω rad = om) (hphirad : rad.totient = phirad)
    (g : ℕ → ℕ)
    (hg_mem : ∀ j : Fin n.totient, g j.1 ∈ coprimeResidues n)
    (hg_mono : ∀ i < phi, ∀ j < phi, i < j → g i < g j)
    (hlhs : ∑ k ∈ Finset.range phi, ((k : ℚ) + 1) * (g k : ℚ) = val)
    (hrhs : (phi : ℚ) / 24 *
      (8 * (n : ℚ) * (phi : ℚ) + 6 * (n : ℚ) +
        2 * (phirad : ℚ) * (-1 : ℚ) ^ om - (2 : ℚ) ^ om) = val) :
    (∑ j : Fin n.totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq n j : ℚ) = val) ∧
      ((n.totient : ℚ) / 24 *
        (8 * (n : ℚ) * (n.totient : ℚ) + 6 * (n : ℚ) +
          2 * ((radical n).totient : ℚ) * (-1 : ℚ) ^ (ω (radical n)) -
            (2 : ℚ) ^ (ω (radical n))) = val) := by
  have hmono : StrictMono (fun j : Fin n.totient ↦ g j.1) := fun i j hij ↦
    hg_mono i.1 (hphi ▸ i.2) j.1 (hphi ▸ j.2) hij
  have ha_eq : ⇑(coprimeSeq n) = fun j : Fin n.totient ↦ g j.1 :=
    (Finset.orderEmbOfFin_unique (card_coprimeResidues n) hg_mem hmono).symm
  refine ⟨?_, ?_⟩
  · rw [ha_eq, Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℚ) + 1) * (g k : ℚ)) n.totient, hphi]
    exact hlhs
  · rw [hrad, homega, hphi, hphirad]; exact hrhs

/-- Concrete verification of Spence's formula at `n = 2` (both sides equal `1`). -/
theorem spence_formula_two :
    (∑ j : Fin (2 : ℕ).totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq 2 j : ℚ) = 1) ∧
      ((2 : ℕ).totient : ℚ) / 24 *
        (8 * (2 : ℚ) * ((2 : ℕ).totient : ℚ) + 6 * (2 : ℚ) +
          2 * ((radical 2).totient : ℚ) * (-1 : ℚ) ^ (ω (radical 2)) -
            (2 : ℚ) ^ (ω (radical 2))) = 1 := by
  have hphi2 : (2 : ℕ).totient = 1 := by decide
  refine spence_formula_eval_aux 1 2 1 1 hphi2
    (by rw [Nat.radical_eq_prod_primeFactors, Nat.Prime.primeFactors (by decide)]; decide)
    (by rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      Nat.Prime.primeFactors (by decide)]; decide)
    hphi2 (fun _ ↦ 1) (fun _ ↦ by decide) (fun _ _ _ _ _ ↦ by omega)
    (by simp) (by norm_num)

/-- Concrete verification of Spence's formula at `n = 3` (both sides equal `5`). -/
theorem spence_formula_three :
    (∑ j : Fin (3 : ℕ).totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq 3 j : ℚ) = 5) ∧
      ((3 : ℕ).totient : ℚ) / 24 *
        (8 * (3 : ℚ) * ((3 : ℕ).totient : ℚ) + 6 * (3 : ℚ) +
          2 * ((radical 3).totient : ℚ) * (-1 : ℚ) ^ (ω (radical 3)) -
            (2 : ℚ) ^ (ω (radical 3))) = 5 := by
  have hphi3 : (3 : ℕ).totient = 2 := by decide
  let g : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 2
  refine spence_formula_eval_aux 2 3 1 2 hphi3
    (by rw [Nat.radical_eq_prod_primeFactors, Nat.Prime.primeFactors (by decide)]; decide)
    (by rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      Nat.Prime.primeFactors (by decide)]; decide)
    hphi3 g (fun j ↦ by fin_cases j <;> decide)
    (fun i hi j hj hij ↦ by simp only [g]; split_ifs <;> omega)
    (by simp [Finset.sum_range_succ, g]; norm_num) (by norm_num)

/-- Concrete verification of Spence's formula at the non-squarefree integer `n = 4`
(`radical 4 = 2`, both sides equal `7`). -/
theorem spence_formula_four :
    (∑ j : Fin (4 : ℕ).totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq 4 j : ℚ) = 7) ∧
      ((4 : ℕ).totient : ℚ) / 24 *
        (8 * (4 : ℚ) * ((4 : ℕ).totient : ℚ) + 6 * (4 : ℚ) +
          2 * ((radical 4).totient : ℚ) * (-1 : ℚ) ^ (ω (radical 4)) -
            (2 : ℚ) ^ (ω (radical 4))) = 7 := by
  have hphi4 : (4 : ℕ).totient = 2 := by decide
  let g : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 3
  refine spence_formula_eval_aux 2 2 1 1 hphi4
    (by rw [Nat.radical_eq_prod_primeFactors, show (4 : ℕ) = 2 ^ 2 by rfl,
      Nat.primeFactors_pow 2 (by decide), Nat.Prime.primeFactors (by decide)]; decide)
    (by rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      Nat.Prime.primeFactors (by decide)]; decide)
    (by decide) g (fun j ↦ by fin_cases j <;> decide)
    (fun i hi j hj hij ↦ by simp only [g]; split_ifs <;> omega)
    (by simp [Finset.sum_range_succ, g]; norm_num) (by norm_num)

/-- Concrete verification of Spence's formula at `n = 6` (both sides equal `11`). -/
theorem spence_formula_six :
    (∑ j : Fin (6 : ℕ).totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq 6 j : ℚ) = 11) ∧
      ((6 : ℕ).totient : ℚ) / 24 *
        (8 * (6 : ℚ) * ((6 : ℕ).totient : ℚ) + 6 * (6 : ℚ) +
          2 * ((radical 6).totient : ℚ) * (-1 : ℚ) ^ (ω (radical 6)) -
            (2 : ℚ) ^ (ω (radical 6))) = 11 := by
  have hphi6 : (6 : ℕ).totient = 2 := by decide
  let g : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 5
  refine spence_formula_eval_aux 2 6 2 2 hphi6
    (by rw [Nat.radical_eq_prod_primeFactors, show (6 : ℕ) = 2 * 3 by rfl,
      Nat.Coprime.primeFactors_mul (by decide), Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide)]; decide)
    (by rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      show (6 : ℕ) = 2 * 3 by rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]; decide)
    hphi6 g (fun j ↦ by fin_cases j <;> decide)
    (fun i hi j hj hij ↦ by simp only [g]; split_ifs <;> omega)
    (by simp [Finset.sum_range_succ, g]; norm_num) (by norm_num)

/-- Concrete verification of Spence's formula at the non-squarefree integer `n = 12`
(`radical 12 = 6`, both sides equal `76`). -/
theorem spence_formula_twelve :
    (∑ j : Fin (12 : ℕ).totient, ((j : ℕ) + 1 : ℚ) * (coprimeSeq 12 j : ℚ) = 76) ∧
      ((12 : ℕ).totient : ℚ) / 24 *
        (8 * (12 : ℚ) * ((12 : ℕ).totient : ℚ) + 6 * (12 : ℚ) +
          2 * ((radical 12).totient : ℚ) * (-1 : ℚ) ^ (ω (radical 12)) -
            (2 : ℚ) ^ (ω (radical 12))) =
        76 := by
  have hphi12 : (12 : ℕ).totient = 4 := by decide
  let g : ℕ → ℕ := fun k ↦
    if k = 0 then 1 else if k = 1 then 5 else if k = 2 then 7 else 11
  refine spence_formula_eval_aux 4 6 2 2 hphi12
    (by rw [Nat.radical_eq_prod_primeFactors, show (12 : ℕ) = 2 ^ 2 * 3 by rfl,
      Nat.Coprime.primeFactors_mul (by decide), Nat.primeFactors_pow 2 (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]; decide)
    (by rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      show (6 : ℕ) = 2 * 3 by rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]; decide)
    (by decide) g (fun j ↦ by fin_cases j <;> decide)
    (fun i hi j hj hij ↦ by interval_cases i <;> interval_cases j <;> simp_all [g])
    (by simp [Finset.sum_range_succ, g]; norm_num) (by norm_num)

end Papers.arxiv_2601_21034
