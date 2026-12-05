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
# Radical Identities, Counting Function, and Divisor-Möbius Sums

This module formalizes the radical identities, the counting interpretation of the Möbius floor
sum $\theta_n(x)$, and divisor-Möbius identities from Steven Brown's paper *"A proof of Spence's
formula using the reciprocity law for Dedekind sums"* (`arXiv:2601.21034v1`,
`Spence_proof_Arxiv.tex`, 2026-01-28) inside `namespace Papers.arxiv_2601_21034`:

- Radical identities (`omega_radical`, `totient_div_radical`, and uniqueness of the squarefree
  kernel `eq_radical_of_squarefree_of_primeFactors`): $\omega(\mathrm{rad}(n)) = \omega(n)$ and
  $\varphi(\mathrm{rad}(n)) / \mathrm{rad}(n) = \varphi(n) / n$.
- Counting property of $\theta_n(x)$ on natural numbers (`thetaSum_natCast_eq_card`) and along
  `coprimeSeq n` (`thetaSum_coprimeSeq`), yielding
  $\sum_{j=1}^{\varphi(n)} j a_j = \sum_{a \in \mathbb{U}(n)} \theta_n(a) a$
  (`sum_coprimeSeq_mul_eq_sum_coprimeResidues_thetaSum`).
- Divisor-Möbius identities `sum_divisors_moebius_mul` and `sum_divisors_moebius_eq_zero`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_21034

open Finset
open UniqueFactorizationMonoid (radical)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.zeta

/-! ### Radical identities -/

/-- The number of distinct prime factors satisfies $\omega(\mathrm{radical}(n)) = \omega(n)$ for
every `n : ℕ`. -/
theorem omega_radical (n : ℕ) : ω (radical n) = ω n := by
  simp_rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_radical]

/-- The totient ratio satisfies
$\frac{\varphi(\mathrm{radical}(n))}{\mathrm{radical}(n)} = \frac{\varphi(n)}{n}$ for `1 ≤ n`. -/
theorem totient_div_radical {n : ℕ} (hn : 1 ≤ n) :
    ((radical n).totient : ℚ) / ((radical n : ℕ) : ℚ) = (n.totient : ℚ) / (n : ℚ) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ((radical n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.radical_pos n).ne'
  rw [Nat.totient_eq_mul_prod_factors (radical n), Nat.totient_eq_mul_prod_factors n,
    Nat.primeFactors_radical]
  field_simp [hn0, hm0]

/-- Any squarefree natural number with the same prime factors as `n` equals `radical n`. -/
theorem eq_radical_of_squarefree_of_primeFactors {n m : ℕ}
    (hm_sq : Squarefree m) (hm_pf : m.primeFactors = n.primeFactors) :
    m = radical n := by
  rw [← Nat.prod_primeFactors_of_squarefree hm_sq, hm_pf, Nat.radical_eq_prod_primeFactors]

/-! ### Counting property of $\theta_n$ and reduced-residue sum reindexing -/

private lemma card_Icc_filter_dvd {x d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun k ↦ d ∣ k)).card = x / d := by
  rw [← Nat.add_sub_cancel (x / d) 1, ← Nat.card_Icc 1 (x / d)]
  refine Finset.card_bij (fun k _ ↦ k / d) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    rcases hk with ⟨⟨hk1, hkx⟩, ⟨m, rfl⟩⟩
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      simp at hk1
    rw [Nat.mul_div_cancel_left m hd]
    exact ⟨hm1, (Nat.le_div_iff_mul_le hd).mpr (mul_comm m d ▸ hkx)⟩
  · intro k₁ hk₁ k₂ hk₂ hEq
    simp only [Finset.mem_filter] at hk₁ hk₂
    rw [← Nat.mul_div_cancel' hk₁.2, hEq, Nat.mul_div_cancel' hk₂.2]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_pos hd hm.1, mul_comm m d ▸ (Nat.le_div_iff_mul_le hd).mp hm.2⟩,
      dvd_mul_right d m⟩

/-- For `1 ≤ n` and any `x : ℕ`, `thetaSum n x` counts the positive integers `≤ x` coprime to
`n`. -/
theorem thetaSum_natCast_eq_card {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    thetaSum n (x : ℝ) = (((Finset.Icc 1 x).filter (fun a ↦ a.Coprime n)).card : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hcardZ : (((Finset.Icc 1 x).filter (fun a ↦ a.Coprime n)).card : ℤ) =
      ∑ d ∈ n.divisors, (μ d) * ((x / d : ℕ) : ℤ) := by
    have h1 : (((Finset.Icc 1 x).filter (fun a ↦ a.Coprime n)).card : ℤ) =
        ∑ k ∈ Finset.Icc 1 x, (∑ d ∈ (k.gcd n).divisors, μ d) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmz := congrArg (fun g : ArithmeticFunction ℤ ↦ g (k.gcd n))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
      rw [hmz]
    have hsplit : ∀ k ∈ Finset.Icc 1 x,
        ∑ d ∈ (k.gcd n).divisors, μ d =
          ∑ d ∈ n.divisors, (if d ∣ k then μ d else 0) := by
      intro k hk
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hdk, hdn⟩, _⟩ ↦ ⟨⟨hdn, hn0⟩, hdk⟩,
        fun ⟨⟨hdn, _⟩, hdk⟩ ↦ ⟨⟨hdk, hdn⟩,
          Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hk0))⟩⟩
    rw [h1, Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_Icc_filter_dvd hd_pos]
  have hcardR := congrArg (Int.cast : ℤ → ℝ) hcardZ
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hcardR
  rw [hcardR, thetaSum_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  congr 1
  have hfl : ⌊(x : ℝ) / (d : ℝ)⌋ = ((x / d : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]
  rw [hfl, Int.cast_natCast]

/-- For `1 ≤ n` and `j : Fin n.totient`, `thetaSum n (coprimeSeq n j)` equals `(j : ℕ) + 1`. -/
theorem thetaSum_coprimeSeq {n : ℕ} (hn : 1 ≤ n) (j : Fin n.totient) :
    thetaSum n (coprimeSeq n j : ℝ) = ((j : ℕ) + 1 : ℝ) := by
  rw [thetaSum_natCast_eq_card hn]
  have hcard : ((Finset.Icc 1 (coprimeSeq n j)).filter (fun a ↦ a.Coprime n)).card =
      (j : ℕ) + 1 := by
    have hbij : (Finset.Icc 1 (coprimeSeq n j)).filter (fun a ↦ a.Coprime n) =
        (Finset.Iic j).map (coprimeSeq n).toEmbedding := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_Iic,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨⟨ha1, ha_le⟩, hcop⟩
        have ha_mem : a ∈ coprimeResidues n :=
          mem_coprimeResidues.mpr
            ⟨ha1, ha_le.trans (mem_coprimeResidues.mp (coprimeSeq_mem n j)).2.1, hcop⟩
        have hs := Finset.map_orderEmbOfFin_univ (coprimeResidues n) (card_coprimeResidues n)
        rw [← coprimeSeq_def] at hs
        rw [← hs, Finset.mem_map] at ha_mem
        obtain ⟨i, _, rfl⟩ := ha_mem
        exact ⟨i, (coprimeSeq_strictMono n).le_iff_le.mp ha_le, rfl⟩
      · rintro ⟨i, hij, rfl⟩
        have hi := mem_coprimeResidues.mp (coprimeSeq_mem n i)
        exact ⟨⟨hi.1, (coprimeSeq_strictMono n).monotone hij⟩, hi.2.2⟩
    rw [hbij, Finset.card_map, Fin.card_Iic]
  rw [hcard]
  push_cast
  ring

/-- Reindexing $\sum_{j=1}^{\varphi(n)} j a_j = \sum_{a \in \mathbb{U}(n)} \theta_n(a) a$ for
`1 ≤ n`. -/
theorem sum_coprimeSeq_mul_eq_sum_coprimeResidues_thetaSum {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℝ) * (coprimeSeq n j : ℝ) =
      ∑ a ∈ coprimeResidues n, thetaSum n (a : ℝ) * (a : ℝ) := by
  have h1 : ∑ j : Fin n.totient, ((j : ℕ) + 1 : ℝ) * (coprimeSeq n j : ℝ) =
      ∑ j : Fin n.totient,
        thetaSum n (coprimeSeq n j : ℝ) * (coprimeSeq n j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [thetaSum_coprimeSeq hn j]
  rw [h1, sum_coprimeSeq_eq_sum_coprimeResidues n (fun a ↦ thetaSum n (a : ℝ) * (a : ℝ))]

/-! ### Divisor-Möbius sums -/

private def idRatArith : ArithmeticFunction ℚ where
  toFun d := (d : ℚ)
  map_zero' := by simp

private lemma isMultiplicative_idRatArith : idRatArith.IsMultiplicative := by
  refine ⟨by simp [idRatArith], fun {m n} _ ↦ ?_⟩
  simp [idRatArith]

/-- Divisor-sum identity $\sum_{d \mid n} \mu(d) d = (-1)^{\omega(m)} \varphi(m)$ where
$m = \mathrm{radical}(n)$, valid for every `1 ≤ n`. -/
theorem sum_divisors_moebius_mul {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (μ d : ℚ) * (d : ℚ) =
      (-1 : ℚ) ^ (ω (radical n)) * ((radical n).totient : ℚ) := by
  have hn0 : n ≠ 0 := by omega
  have hprod := isMultiplicative_idRatArith.prodPrimeFactors_one_sub idRatArith hn0
  dsimp [idRatArith] at hprod
  have hsum : ∑ d ∈ n.divisors, (μ d : ℚ) * (d : ℚ) = ∏ p ∈ n.primeFactors, (1 - (p : ℚ)) := by
    rw [hprod]
  rw [hsum, omega_radical, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hphi_rad : ((radical n).totient : ℚ) = ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    have hm0 : ((radical n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.radical_pos n).ne'
    rw [Nat.totient_eq_mul_prod_factors (radical n), Nat.primeFactors_radical,
      Nat.radical_eq_prod_primeFactors, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
    field_simp [hpQ]
  rw [hphi_rad, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  ring

/-- Vanishing of the divisor sum $\sum_{d \mid n} \mu(d) = 0$ for every `1 < n`. -/
theorem sum_divisors_moebius_eq_zero {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, (μ d : ℚ) = 0 := by
  have hmz := congrArg (fun g : ArithmeticFunction ℤ ↦ g n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))] at hmz
  have hq := congrArg (Int.cast : ℤ → ℚ) hmz
  push_cast at hq
  exact hq

end Papers.arxiv_2601_21034
