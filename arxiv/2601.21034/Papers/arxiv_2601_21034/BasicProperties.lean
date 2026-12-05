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

public import Papers.arxiv_2601_21034.Defs

/-!
# Basic Arithmetic and Sawtooth Identities for Spence's Formula

This module establishes the elementary Möbius, sawtooth, and Dedekind-sum identities from
Sections 2 and 3 of Steven Brown's paper *"A proof of Spence's formula using the reciprocity law
for Dedekind sums"* (`arXiv:2601.21034v1`, `Spence_proof_Arxiv.tex`, 2026-01-28):

- Divisor-sum identities $\sum_{d \mid n} \mu(d) / d = \varphi(n) / n$ over `ℚ` and `ℝ`, and the
  linear relation $\theta_n(x) + \nu_n(x) = x \varphi(n) / n$.
- Möbius transformation of sums over the reduced residue set $\mathbb{U}(n)$.
- Piecewise characterization of the sawtooth function $(\!(x)\!)$, antisymmetry
  $(\!(x)\!) + (\!(-x)\!) = 0$, and vanishing sums over $\mathbb{U}(n)$ and $\{1, \dots, b - 1\}$
  (`sum_Icc_periodicBernoulli_one_mul_div`).
- Bridge identities to `GaussSum.dedekindSum` and scaling invariance $s(ac, bc) = s(a, b)$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_21034

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Möbius divisor identities and transformation over $\mathbb{U}(n)$ -/

private def invRatArith : ArithmeticFunction ℚ where
  toFun d := (d : ℚ)⁻¹
  map_zero' := by simp

private lemma isMultiplicative_invRatArith : invRatArith.IsMultiplicative := by
  refine ⟨by simp [invRatArith], fun {m n} _ ↦ ?_⟩
  simp [invRatArith, mul_comm]

/-- Rational divisor-sum identity $\sum_{d \mid n} \mu(d) / d = \varphi(n) / n$ for `1 ≤ n`. -/
theorem sum_divisors_moebius_div_eq_totient_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (μ d : ℚ) / (d : ℚ) = (n.totient : ℚ) / (n : ℚ) := by
  have hn0 : n ≠ 0 := by omega
  have hprod := isMultiplicative_invRatArith.prodPrimeFactors_one_sub invRatArith hn0
  dsimp [invRatArith] at hprod
  have hphi := Nat.totient_eq_mul_prod_factors n
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [eq_div_iff hnQ, mul_comm, hphi]
  congr 1
  rw [hprod]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [div_eq_mul_inv]

/-- Real divisor-sum identity $\sum_{d \mid n} \mu(d) / d = \varphi(n) / n$ for positive `n`. -/
theorem sum_divisors_moebius_div_eq_totient_div_real {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (μ d : ℝ) / (d : ℝ) = (n.totient : ℝ) / (n : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (sum_divisors_moebius_div_eq_totient_div hn)
  push_cast at h
  exact h

/-- Linear decomposition `thetaSum n x + nuSum n x = x * (n.totient : ℝ) / (n : ℝ)`. -/
theorem thetaSum_add_nuSum {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    thetaSum n x + nuSum n x = x * (n.totient : ℝ) / (n : ℝ) := by
  rw [thetaSum_def, nuSum_def, ← Finset.sum_add_distrib]
  have hterm : ∀ d ∈ n.divisors,
      (μ d : ℝ) * (⌊x / (d : ℝ)⌋ : ℝ) + (μ d : ℝ) * Int.fract (x / (d : ℝ)) =
        x * ((μ d : ℝ) / (d : ℝ)) := fun d _ ↦ by
    rw [← mul_add, Int.floor_add_fract]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_divisors_moebius_div_eq_totient_div_real hn, mul_div_assoc]

/-- Möbius transformation of a sum over `coprimeResidues n` into divisor-indexed sums. -/
theorem sum_coprimeResidues_eq {M : Type*} [AddCommGroup M]
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ → M) :
    ∑ a ∈ coprimeResidues n, f a =
      ∑ d ∈ n.divisors, (μ d) • ∑ k ∈ Finset.Icc 1 (n / d), f (d * k) := by
  have hIcc : ∑ a ∈ coprimeResidues n, f a =
      ∑ k ∈ Finset.Icc 1 n, (∑ d ∈ (k.gcd n).divisors, μ d) • f k := by
    rw [coprimeResidues_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmz := congrArg (fun g : ArithmeticFunction ℤ ↦ g (k.gcd n))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
    rw [hmz]
    by_cases hcop : k.Coprime n <;> simp [hcop]
  rw [hIcc]
  have hsplit : ∀ k ∈ Finset.Icc 1 n,
      (∑ d ∈ (k.gcd n).divisors, μ d) • f k =
        ∑ d ∈ n.divisors, (if d ∣ k then μ d • f k else 0) := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hn0 : n ≠ 0 := by omega
    rw [Finset.sum_smul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hdk, hdn⟩, _⟩ ↦ ⟨⟨hdn, hn0⟩, hdk⟩,
      fun ⟨⟨hdn, _⟩, hdk⟩ ↦ ⟨⟨hdk, hdn⟩,
        Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hk0))⟩⟩
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_bij (fun k _ ↦ k / d) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    rcases hk with ⟨⟨hk1, hkn⟩, ⟨m, rfl⟩⟩
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      simp at hk1
    rw [Nat.mul_div_cancel_left m hd_pos]
    exact ⟨hm1, (Nat.le_div_iff_mul_le hd_pos).mpr (mul_comm m d ▸ hkn)⟩
  · intro k₁ hk₁ k₂ hk₂ hEq
    simp only [Finset.mem_filter] at hk₁ hk₂
    rw [← Nat.mul_div_cancel' hk₁.2, hEq, Nat.mul_div_cancel' hk₂.2]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_pos hd_pos hm.1, mul_comm m d ▸ (Nat.le_div_iff_mul_le hd_pos).mp hm.2⟩,
      dvd_mul_right d m⟩
  · intro k hk
    simp only [Finset.mem_filter] at hk
    rw [Nat.mul_div_cancel' hk.2]

/-- Rational-valued specialization of `sum_coprimeResidues_eq` for positive `n`. -/
theorem sum_coprimeResidues_eq_rat {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℚ) :
    ∑ a ∈ coprimeResidues n, f a =
      ∑ d ∈ n.divisors, (μ d : ℚ) * ∑ k ∈ Finset.Icc 1 (n / d), f (d * k) := by
  simpa only [zsmul_eq_mul] using sum_coprimeResidues_eq hn f

/-- Real-valued specialization of `sum_coprimeResidues_eq` for positive `n`. -/
theorem sum_coprimeResidues_eq_real {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ a ∈ coprimeResidues n, f a =
      ∑ d ∈ n.divisors, (μ d : ℝ) * ∑ k ∈ Finset.Icc 1 (n / d), f (d * k) := by
  simpa only [zsmul_eq_mul] using sum_coprimeResidues_eq hn f

/-! ### Sawtooth function $(\!(x)\!)$ and vanishing sums -/

/-- Piecewise characterization of `Real.periodicBernoulli 1`: `0` on integers and
`Int.fract x - 1 / 2` elsewhere. -/
theorem periodicBernoulli_one_eq_ite_int (x : ℝ) [Decidable (∃ k : ℤ, (k : ℝ) = x)] :
    Real.periodicBernoulli 1 x =
      if (∃ k : ℤ, (k : ℝ) = x) then 0 else Int.fract x - 1 / 2 := by
  rw [Real.periodicBernoulli_one]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (Int.fract_eq_zero_iff.mp h1))
  · exact False.elim (h1 (Int.fract_eq_zero_iff.mpr h2))
  · rfl

/-- Antisymmetry $(\!(x)\!) + (\!(-x)\!) = 0$ for all `x : ℝ`. -/
theorem periodicBernoulli_one_add_neg (x : ℝ) :
    Real.periodicBernoulli 1 x + Real.periodicBernoulli 1 (-x) = 0 := by
  rw [Real.periodicBernoulli_neg 1 x]
  ring

/-- Vanishing sawtooth sum over `coprimeResidues n` for `1 < n` and any divisor `d ∣ n`. -/
theorem sum_coprimeResidues_periodicBernoulli_div {n d : ℕ} (hn : 1 < n) (hd : d ∣ n) :
    ∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) = 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [zero_dvd_iff] at hd
    omega
  obtain ⟨q, hq⟩ := hd
  have hflip : ∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) =
      ∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 (-((a : ℝ) / (d : ℝ))) := by
    conv_lhs =>
      rw [← sum_coprimeResidues_sub hn (fun a ↦ Real.periodicBernoulli 1 ((a : ℝ) / d))]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ n := (mem_coprimeResidues.mp ha).2.1
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hshift : ((n - a : ℕ) : ℝ) / (d : ℝ) = -((a : ℝ) / (d : ℝ)) + ((q : ℤ) : ℝ) := by
      rw [Nat.cast_sub ha_le, hq]
      push_cast
      field_simp [hdR]
      ring
    rw [hshift, Real.periodicBernoulli_add_intCast]
  have h2 : 2 * ∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) = 0 := by
    calc 2 * ∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ))
        = (∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ))) +
            (∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ))) := two_mul _
      _ = (∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ))) +
            (∑ a ∈ coprimeResidues n, Real.periodicBernoulli 1 (-((a : ℝ) / (d : ℝ)))) := by
          nth_rw 2 [hflip]
      _ = ∑ a ∈ coprimeResidues n,
            (Real.periodicBernoulli 1 ((a : ℝ) / (d : ℝ)) +
              Real.periodicBernoulli 1 (-((a : ℝ) / (d : ℝ)))) :=
            (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun a _ ↦ periodicBernoulli_one_add_neg _
  linarith

/-- Vanishing sawtooth sum over `Finset.Icc 1 (b - 1)` for arbitrary `a : ℤ` and `b : ℕ`. -/
theorem sum_Icc_periodicBernoulli_one_int_mul_div (a : ℤ) (b : ℕ) :
    ∑ j ∈ Finset.Icc 1 (b - 1),
      Real.periodicBernoulli 1 ((j : ℝ) * (a : ℝ) / (b : ℝ)) = 0 := by
  rcases le_or_gt b 1 with hb1 | hb1
  · have hb0 : b - 1 = 0 := by omega
    simp [hb0]
  · have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let S : ℝ := ∑ j ∈ Finset.Icc 1 (b - 1),
      Real.periodicBernoulli 1 ((j : ℝ) * (a : ℝ) / (b : ℝ))
    have hflip : S = ∑ j ∈ Finset.Icc 1 (b - 1),
        Real.periodicBernoulli 1 (-((j : ℝ) * (a : ℝ) / (b : ℝ))) := by
      dsimp [S]
      refine Finset.sum_bij (fun j _ ↦ b - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ hEq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨b - k, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hcast : -(((b - j : ℕ) : ℝ) * (a : ℝ) / (b : ℝ)) =
            (j : ℝ) * (a : ℝ) / (b : ℝ) + ((-a : ℤ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Int.cast_neg]
          field_simp [hb0]
          ring
        rw [hcast, Real.periodicBernoulli_add_intCast]
    have h2S : 2 * S = 0 := by
      calc 2 * S = S + S := two_mul S
        _ = (∑ j ∈ Finset.Icc 1 (b - 1),
              Real.periodicBernoulli 1 ((j : ℝ) * (a : ℝ) / (b : ℝ))) +
            (∑ j ∈ Finset.Icc 1 (b - 1),
              Real.periodicBernoulli 1 (-((j : ℝ) * (a : ℝ) / (b : ℝ)))) := by
            nth_rw 2 [hflip]
        _ = ∑ j ∈ Finset.Icc 1 (b - 1),
              (Real.periodicBernoulli 1 ((j : ℝ) * (a : ℝ) / (b : ℝ)) +
               Real.periodicBernoulli 1 (-((j : ℝ) * (a : ℝ) / (b : ℝ)))) :=
            (Finset.sum_add_distrib).symm
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ periodicBernoulli_one_add_neg _
    linarith

/-- Vanishing sawtooth sum over `Finset.Icc 1 (b - 1)` for natural numbers `a b : ℕ`. -/
theorem sum_Icc_periodicBernoulli_one_mul_div (a b : ℕ) :
    ∑ j ∈ Finset.Icc 1 (b - 1),
      Real.periodicBernoulli 1 ((j : ℝ) * (a : ℝ) / (b : ℝ)) = 0 := by
  simpa using sum_Icc_periodicBernoulli_one_int_mul_div (a : ℤ) b

/-! ### Dedekind sum bridge and scaling invariance $s(ac, bc) = s(a, b)$ -/

/-- Bridge from `GaussSum.dedekindSum b a` to the sum over `Finset.Icc 1 a` in `ℚ`. -/
theorem dedekindSum_eq_sum_Icc {a : ℕ} (ha : 0 < a) (b : ℤ) :
    GaussSum.dedekindSum b (a : ℤ) =
      ∑ k ∈ Finset.Icc 1 a,
        Rat.periodicBernoulli 1 ((k : ℚ) * (b : ℚ) / (a : ℚ)) *
          Rat.periodicBernoulli 1 ((k : ℚ) / (a : ℚ)) := by
  rw [GaussSum.dedekindSum_def, Int.natAbs_natCast]
  have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIcc : Finset.Icc 1 a = insert a (Finset.Ico 1 a) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have h0 : Rat.periodicBernoulli 1 ((0 : ℕ) / (a : ℚ)) *
      Rat.periodicBernoulli 1 ((b : ℚ) * (0 : ℕ) / (a : ℚ)) = 0 := by simp
  have ha_term : Rat.periodicBernoulli 1 ((a : ℚ) * (b : ℚ) / (a : ℚ)) *
      Rat.periodicBernoulli 1 ((a : ℚ) / (a : ℚ)) = 0 := by
    rw [div_self haQ, Rat.periodicBernoulli_one_of_fract_eq_zero Int.fract_one, mul_zero]
  rw [h0, zero_add, ha_term, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (b : ℚ) (k : ℚ), mul_comm (Rat.periodicBernoulli 1 ((k : ℚ) / (a : ℚ)))]

/-- Real-valued bridge from `GaussSum.dedekindSum b a` to the sum over `Finset.Icc 1 a`. -/
theorem cast_dedekindSum_eq_sum_Icc {a : ℕ} (ha : 0 < a) (b : ℤ) :
    (GaussSum.dedekindSum b (a : ℤ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 a,
        Real.periodicBernoulli 1 ((k : ℝ) * (b : ℝ) / (a : ℝ)) *
          Real.periodicBernoulli 1 ((k : ℝ) / (a : ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (dedekindSum_eq_sum_Icc ha b)
  push_cast at h
  rw [h]

private lemma sum_range_cast_real (c : ℕ) :
    ∑ i ∈ Finset.range c, (i : ℝ) = (c : ℝ) * ((c : ℝ) - 1) / 2 := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_Icc_eq_sum_range_sub_add {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 m, f k = (∑ k ∈ Finset.range m, f k) - f 0 + f m := by
  have h1 : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have h2 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  ring

private lemma inner_periodicBernoulli_sum {b c j : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hj1 : 1 ≤ j) (hjb : j < b) :
    ∑ i ∈ Finset.range c,
        Real.periodicBernoulli 1 (((b : ℝ) * i + j) / ((b * c : ℕ) : ℝ)) =
      (j : ℝ) / (b : ℝ) - 1 / 2 := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hterm : ∀ i ∈ Finset.range c,
      Real.periodicBernoulli 1 (((b : ℝ) * i + j) / ((b * c : ℕ) : ℝ)) =
        (i : ℝ) / (c : ℝ) + (j : ℝ) / ((b * c : ℕ) : ℝ) - 1 / 2 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hpos : 0 < ((b : ℝ) * i + j) / ((b * c : ℕ) : ℝ) := by
      have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      exact div_pos (by positivity) (Nat.cast_pos.mpr hbc)
    have hlt : ((b : ℝ) * i + j) / ((b * c : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr hbc)]
      have hnat : b * i + j < b * c := by
        calc b * i + j < b * i + b := by omega
          _ = b * (i + 1) := by ring
          _ ≤ b * c := Nat.mul_le_mul_left b hi
      exact_mod_cast hnat
    have hfr : Int.fract (((b : ℝ) * i + j) / ((b * c : ℕ) : ℝ)) =
        ((b : ℝ) * i + j) / ((b * c : ℕ) : ℝ) := Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩
    rw [Real.periodicBernoulli_of_fract_ne_zero 1 (by rw [hfr]; exact hpos.ne'),
      bernoulliFun_one, hfr]
    push_cast
    field_simp [hbR, hcR]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
    sum_range_cast_real c, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp [hbR, hcR]
  ring

/-- Scaling invariance `s(a * c, b * c) = s(a, b)` for `a : ℤ` and positive `b, c : ℕ`. -/
theorem dedekindSum_mul_pos (a : ℤ) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    GaussSum.dedekindSum (a * (c : ℤ)) ((b * c : ℕ) : ℤ) = GaussSum.dedekindSum a (b : ℤ) := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  apply Rat.cast_injective (α := ℝ)
  rw [cast_dedekindSum_eq_sum_Icc hbc (a * c), cast_dedekindSum_eq_sum_Icc hb a]
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hzero : Real.periodicBernoulli 1 ((0 : ℕ) * ((a * c : ℤ) : ℝ) / ((b * c : ℕ) : ℝ)) *
      Real.periodicBernoulli 1 ((0 : ℕ) / ((b * c : ℕ) : ℝ)) = 0 := by simp
  have htop :
      Real.periodicBernoulli 1 (((b * c : ℕ) : ℝ) * ((a * c : ℤ) : ℝ) / ((b * c : ℕ) : ℝ)) *
        Real.periodicBernoulli 1 (((b * c : ℕ) : ℝ) / ((b * c : ℕ) : ℝ)) = 0 := by
    have hbcr : ((b * c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbc.ne'
    rw [div_self hbcr, Real.periodicBernoulli_one_of_fract_eq_zero Int.fract_one, mul_zero]
  rw [sum_Icc_eq_sum_range_sub_add hbc, hzero, htop, sub_zero, add_zero]
  have hbij : ∑ k ∈ Finset.range (b * c),
        Real.periodicBernoulli 1 ((k : ℝ) * ((a * c : ℤ) : ℝ) / ((b * c : ℕ) : ℝ)) *
          Real.periodicBernoulli 1 ((k : ℝ) / ((b * c : ℕ) : ℝ)) =
      ∑ p ∈ Finset.range c ×ˢ Finset.range b,
        Real.periodicBernoulli 1 ((p.2 : ℝ) * (a : ℝ) / (b : ℝ)) *
          Real.periodicBernoulli 1 (((b : ℝ) * p.1 + p.2) / ((b * c : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ (k / b, k % b)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr (mul_comm b c ▸ hk), Nat.mod_lt k hb⟩
    · intro k₁ _ k₂ _ hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      dsimp at h1 h2
      rw [← Nat.div_add_mod k₁ b, ← Nat.div_add_mod k₂ b, h1, h2]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨b * p.1 + p.2, Finset.mem_range.mpr ?_, ?_⟩
      · calc b * p.1 + p.2 < b * p.1 + b := by omega
          _ = b * (p.1 + 1) := by ring
          _ ≤ b * c := Nat.mul_le_mul_left b hp.1
      · ext
        · dsimp; rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hp.2, add_zero]
        · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
    · intro k _
      have hkc : (k : ℝ) = (b : ℝ) * (k / b : ℕ) + (k % b : ℕ) := by
        exact_mod_cast (Nat.div_add_mod k b).symm
      have hk_arg1 : (k : ℝ) * ((a * c : ℤ) : ℝ) / ((b * c : ℕ) : ℝ) =
          ((k % b : ℕ) : ℝ) * (a : ℝ) / (b : ℝ) + ((a * ((k / b : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hq : ((a * ((k / b : ℕ) : ℤ) : ℤ) : ℝ) = (a : ℝ) * ((k / b : ℕ) : ℝ) := by
          rw [Int.cast_mul, Int.cast_natCast]
        rw [hkc, hq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        field_simp [hbR, hcR]
        ring
      have hk_arg2 : (k : ℝ) / ((b * c : ℕ) : ℝ) =
          ((b : ℝ) * (k / b : ℕ) + (k % b : ℕ)) / ((b * c : ℕ) : ℝ) := by rw [hkc]
      rw [hk_arg1, Real.periodicBernoulli_add_intCast, hk_arg2]
  rw [hbij, Finset.sum_product_right]
  have hr_split : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hr_split, Finset.sum_insert (by simp)]
  have hj0 : ∑ i ∈ Finset.range c,
      Real.periodicBernoulli 1 ((0 : ℕ) * (a : ℝ) / (b : ℝ)) *
        Real.periodicBernoulli 1 (((b : ℝ) * i + (0 : ℕ)) / ((b * c : ℕ) : ℝ)) = 0 := by simp
  rw [hj0, zero_add]
  have hinner : ∀ j ∈ Finset.Ico 1 b,
      (∑ i ∈ Finset.range c,
        Real.periodicBernoulli 1 ((j : ℝ) * (a : ℝ) / (b : ℝ)) *
          Real.periodicBernoulli 1 (((b : ℝ) * i + j) / ((b * c : ℕ) : ℝ))) =
        Real.periodicBernoulli 1 ((j : ℝ) * (a : ℝ) / (b : ℝ)) *
          ((j : ℝ) / (b : ℝ) - 1 / 2) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    rw [← Finset.mul_sum, inner_periodicBernoulli_sum hb hc hj.1 hj.2]
  rw [Finset.sum_congr rfl hinner]
  have hrhs_zero : Real.periodicBernoulli 1 ((0 : ℕ) * (a : ℝ) / (b : ℝ)) *
      Real.periodicBernoulli 1 ((0 : ℕ) / (b : ℝ)) = 0 := by simp
  have hrhs_top : Real.periodicBernoulli 1 ((b : ℝ) * (a : ℝ) / (b : ℝ)) *
      Real.periodicBernoulli 1 ((b : ℝ) / (b : ℝ)) = 0 := by
    rw [div_self hbR, Real.periodicBernoulli_one_of_fract_eq_zero Int.fract_one, mul_zero]
  rw [sum_Icc_eq_sum_range_sub_add hb, hr_split, Finset.sum_insert (by simp),
    hrhs_zero, zero_add, hrhs_top, sub_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hpos : 0 < (j : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr hj.1) (Nat.cast_pos.mpr hb)
  have hlt : (j : ℝ) / (b : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hb)).mpr (Nat.cast_lt.mpr hj.2)
  have hfr : Int.fract ((j : ℝ) / (b : ℝ)) = (j : ℝ) / (b : ℝ) :=
    Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩
  congr 1
  rw [Real.periodicBernoulli_of_fract_ne_zero 1 (by rw [hfr]; exact hpos.ne'),
    bernoulliFun_one, hfr]

end Papers.arxiv_2601_21034
