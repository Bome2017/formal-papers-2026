module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Thejitha, S. N. Fathima, "Overcolored
   Partition Restricted by Parity of the Parts", arXiv:2603.01669 (v3),
   https://arxiv.org/abs/2603.01669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01669.GeneratingFunctions
public import Papers.arxiv_2603_01669.ThetaDissection

/-!
# Congruences Modulo Prime $p \ge 3$ for Parity-Restricted Overcolored Partitions

Formalizes Section 5 (`Congruences modulo prime p >= 3`), Theorem 1.7 (`\label{tmod3}`), and
Theorem 1.8 (`\label{tmodp}`) of `Paper_4.tex` (`arXiv:2603.01669v3`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.01669».overcoloredSeries_eq_eulerProd`,
  `Papers.«arxiv-2603.01669».overcoloredCount_prime_shift_modEq`: Euler-product expression of
  $\bar{A}_{r,s}(q)$ and specialization of the repaired prime-power shift lemma to
  $\bar{a}_{r,s}(n)$.
- `Papers.«arxiv-2603.01669».dissect_ramanujanPhi_eq_zero`,
  `Papers.«arxiv-2603.01669».dissect_expand_two_rescale_neg_one_ramanujanPhi_eq_zero`:
  vanishing of $p$-dissections of $\phi(q)$ and $\phi(-q^2)$ at quadratic non-residues mod $p$.
- `Papers.«arxiv-2603.01669».overcoloredCount_mod_three_one`,
  `Papers.«arxiv-2603.01669».overcoloredCount_mod_three_two`,
  `Papers.«arxiv-2603.01669».overcoloredCount_five_one_mod_three_two`,
  `Papers.«arxiv-2603.01669».overcoloredCount_five_one_one_not_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_five_one_mod_three_one_false`: base congruences,
  repaired shifted infinite families modulo $3$, and counterexample to the misprinted `3n + 1`
  index.
- `Papers.«arxiv-2603.01669».overcoloredCount_mod_prime_of_not_isSquare`,
  `Papers.«arxiv-2603.01669».overcoloredCount_mod_prime_of_not_isSquare_inv_two_mul`: infinite
  families of congruences modulo odd primes $p \ge 3$ governed by quadratic non-residues $r$ and
  $2^{-1} r$ modulo $p$, together with non-vacuity instantiations at $p = 5$.

## Source correspondence

Corresponds to Theorem 1.7, Theorem 1.8, and Section 5 of
`Paper_4.tex` (`arXiv:2603.01669v3`):
- L239–246, L492–507 (`\label{tmod3}`): `overcoloredCount_mod_three_one` (`\eqref{e1.20}`),
  `overcoloredCount_mod_three_two` (`\eqref{e1.21}`), and
  `overcoloredCount_five_one_mod_three_two` (repaired `\eqref{e1.22}`).
- L248–260, L509–525 (`\label{tmodp}`): `overcoloredCount_mod_prime_of_not_isSquare`
  (`\eqref{e1.23}`) and `overcoloredCount_mod_prime_of_not_isSquare_inv_two_mul`
  (`\eqref{e1.24}`).

## Formalization notes

- Equation `\eqref{e1.22}` (`Paper_4.tex:244`) misprints `3n + 1` in
  $\bar{a}_{3(k-j)+5, 3k+1}(3n+1) \equiv 0 \pmod 3$, whereas the proof (`L500–507`) establishes
  the congruence at index `3n + 2`. At `k = j = n = 0`,
  $\bar{a}_{5,1}(1) = 2 \not\equiv 0 \pmod 3$
  (`overcoloredCount_five_one_one_not_modEq`, `overcoloredCount_five_one_mod_three_one_false`);
  `overcoloredCount_five_one_mod_three_two` formalizes the repaired `3 * n + 2` statement.
- Line `519` writes `a_{p-1, p}(n)` without the overbar where `\bar{a}_{p-1, p}(n)` is intended.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Euler-Product Shift Lemma for `overcoloredCount` -/

section ShiftBridge

/-- Representation of the parity-restricted overcolored generating series
`overcoloredSeries R r s` as an Euler product `eulerProd R` with numerator base `[2]` and
denominator bases `[1, 4]`. -/
theorem overcoloredSeries_eq_eulerProd (R : Type*) [CommRing R] (r s : ℕ) :
    overcoloredSeries R r s =
      eulerProd R (fun _ : Fin 1 ↦ 2) (fun _ ↦ NeZero.ne 2) (fun _ ↦ 3 * (s : ℤ) - 2 * r)
        (fun i : Fin 2 ↦ if i = 0 then 1 else 4) (fun i ↦ by fin_cases i <;> decide)
        (fun i : Fin 2 ↦ if i = 0 then 2 * (s : ℤ) else (s : ℤ) - r) := by
  rw [overcoloredSeries_eq_eulerPow, eulerProd_def]
  have hnum : (∏ _ : Fin 1, eulerPow R 2 (NeZero.ne 2) (3 * (s : ℤ) - 2 * r)) =
      eulerPow R 2 (NeZero.ne 2) (3 * (s : ℤ) - 2 * r) := by
    simp
  have hden :
      (∏ i : Fin 2,
          eulerPow R (if i = 0 then 1 else 4) (by fin_cases i <;> decide)
            (-(if i = 0 then 2 * (s : ℤ) else (s : ℤ) - r))) =
        eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) * eulerPow R 4 (NeZero.ne 4) ((r : ℤ) - s) := by
    rw [Fin.prod_univ_two]
    have h0 :
        eulerPow R (if (0 : Fin 2) = 0 then 1 else 4) (by decide)
            (-(if (0 : Fin 2) = 0 then 2 * (s : ℤ) else (s : ℤ) - r)) =
          eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) := by
      rw [eulerPow_congr_index _ one_ne_zero (by decide)]
      congr 1
    have h1 :
        eulerPow R (if (1 : Fin 2) = 0 then 1 else 4) (by decide)
            (-(if (1 : Fin 2) = 0 then 2 * (s : ℤ) else (s : ℤ) - r)) =
          eulerPow R 4 (NeZero.ne 4) ((r : ℤ) - s) := by
      rw [eulerPow_congr_index _ (NeZero.ne 4) (by decide)]
      congr 1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      ring
    exact congrArg₂ (· * ·) h0 h1
  rw [hnum, hden, mul_assoc]

/-- Specialization of the prime-power shift lemma to `overcoloredCount`: if
$\bar{a}_{r_0, s_0}(p^\lambda m + C) \equiv 0 \pmod p$ for all $m \ge 0$ with
$0 \le C \le p^\lambda - 1$, then
$\bar{a}_{p^\lambda(k-j)+r_0, p^\lambda k + s_0}(p^\lambda n + C) \equiv 0 \pmod p$ for all
$j \le k$ and $n \ge 0$. -/
theorem overcoloredCount_prime_shift_modEq {p lam C r₀ s₀ k j : ℕ}
    (hp : p.Prime) (hlam : 1 ≤ lam) (hCp : C ≤ p ^ lam - 1) (hjk : j ≤ k)
    (hA : ∀ m : ℕ, (overcoloredCount r₀ s₀ (p ^ lam * m + C) : ℤ) ≡ 0 [ZMOD (p : ℕ)]) :
    ∀ n : ℕ,
      (overcoloredCount (p ^ lam * (k - j) + r₀) (p ^ lam * k + s₀)
        (p ^ lam * n + C) : ℤ) ≡ 0 [ZMOD (p : ℕ)] := by
  let α : Fin 1 → ℕ := fun _ ↦ 2
  have hα : ∀ i, α i ≠ 0 := fun _ ↦ NeZero.ne 2
  let γ : Fin 1 → ℤ := fun _ ↦ 3 * (s₀ : ℤ) - 2 * r₀
  let a : Fin 1 → ℤ := fun _ ↦ (k : ℤ) + 2 * j
  let β : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 4
  have hβ : ∀ i, β i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  let δ : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 * (s₀ : ℤ) else (s₀ : ℤ) - r₀
  let b : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 * (k : ℤ) else (j : ℤ)
  have hA' : ∀ m : ℕ,
      coeff (p ^ lam * m + C) (eulerProd ℤ α hα γ β hβ δ) ≡ 0 [ZMOD (p : ℕ)] := by
    intro m
    have hser := overcoloredSeries_eq_eulerProd ℤ r₀ s₀
    have hc : coeff (p ^ lam * m + C) (eulerProd ℤ α hα γ β hβ δ) =
        (overcoloredCount r₀ s₀ (p ^ lam * m + C) : ℤ) := by
      rw [← hser, coeff_overcoloredSeries]
    rw [hc]
    exact hA m
  intro n
  have hshift := eulerProd_dvd_prime_shift_modEq hp hlam hCp α hα γ a β hβ δ b hA' n
  have hB : eulerProd ℤ α hα (fun i ↦ a i * (p ^ lam : ℕ) + γ i)
        β hβ (fun i ↦ b i * (p ^ lam : ℕ) + δ i) =
      overcoloredSeries ℤ (p ^ lam * (k - j) + r₀) (p ^ lam * k + s₀) := by
    rw [overcoloredSeries_eq_eulerProd ℤ (p ^ lam * (k - j) + r₀) (p ^ lam * k + s₀)]
    have hγ : (fun i : Fin 1 ↦ a i * (p ^ lam : ℕ) + γ i) =
        fun _ : Fin 1 ↦
          3 * ((p ^ lam * k + s₀ : ℕ) : ℤ) - 2 * ((p ^ lam * (k - j) + r₀ : ℕ) : ℤ) := by
      ext _
      dsimp only [a, γ]
      push_cast
      rw [Int.ofNat_sub hjk]
      ring
    have hδ : (fun i : Fin 2 ↦ b i * (p ^ lam : ℕ) + δ i) =
        fun i : Fin 2 ↦
          if i = 0 then 2 * ((p ^ lam * k + s₀ : ℕ) : ℤ)
          else ((p ^ lam * k + s₀ : ℕ) : ℤ) - ((p ^ lam * (k - j) + r₀ : ℕ) : ℤ) := by
      ext i
      fin_cases i
      · dsimp only [b, δ]
        split_ifs with h
        · push_cast
          ring
        · exact absurd rfl h
      · dsimp only [b, δ]
        split_ifs with h
        · exact absurd h (by decide)
        · push_cast
          rw [Int.ofNat_sub hjk]
          ring
    rw [hγ, hδ]
  rw [hB] at hshift
  simpa only [coeff_overcoloredSeries] using hshift

end ShiftBridge

/-! ### Vanishing Dissections of $\phi(q)$ and $\phi(-q^2)$ -/

section DissectionVanishing

/-- If `r : ℕ` is not a square modulo `p`, then `dissect p r (ramanujanPhi (ZMod p)) = 0`. -/
theorem dissect_ramanujanPhi_eq_zero {p r : ℕ} (hnr : ¬ IsSquare (r : ZMod p)) :
    dissect p r (ramanujanPhi (ZMod p)) = 0 := by
  ext m
  rw [coeff_dissect, map_zero]
  refine coeff_ramanujanPhi_eq_zero (ZMod p) fun ⟨u, hu⟩ ↦ hnr ?_
  have hu' : ((p * m + r : ℕ) : ZMod p) = ((u ^ 2 : ℕ) : ZMod p) := by rw [hu, sq]
  push_cast at hu'
  rw [ZMod.natCast_self, zero_mul, zero_add] at hu'
  exact ⟨(u : ZMod p), by rw [← sq, hu']⟩

/-- If `p ≥ 3` is prime and `(2 : ZMod p)⁻¹ * (r : ZMod p)` is not a square in `ZMod p`, then
`dissect p r (expand 2 (NeZero.ne 2) (rescale (-1 : ZMod p) (ramanujanPhi (ZMod p)))) = 0`. -/
theorem dissect_expand_two_rescale_neg_one_ramanujanPhi_eq_zero {p r : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hnr : ¬ IsSquare ((2 : ZMod p)⁻¹ * (r : ZMod p))) :
    dissect p r (expand 2 (NeZero.ne 2) (rescale (-1 : ZMod p) (ramanujanPhi (ZMod p)))) = 0 := by
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd ↦ by
    have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have hu2 : IsUnit (2 : ZMod p) := by
    have hu := (ZMod.unitOfCoprime 2 hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hu
  ext m
  rw [coeff_dissect, map_zero, coeff_expand 2 (NeZero.ne 2)]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have hdiv : (p * m + r) / 2 = q := by omega
    rw [coeff_rescale, hdiv]
    by_cases hsq : IsSquare q
    · exfalso
      obtain ⟨u, hu⟩ := hsq
      have hpr : ((p * m + r : ℕ) : ZMod p) = ((2 * u ^ 2 : ℕ) : ZMod p) := by
        rw [hq, hu, sq]
      push_cast at hpr
      rw [ZMod.natCast_self, zero_mul, zero_add] at hpr
      have hmul : (2 : ZMod p)⁻¹ * (r : ZMod p) = (u : ZMod p) ^ 2 := by
        calc (2 : ZMod p)⁻¹ * (r : ZMod p)
            = (2 : ZMod p)⁻¹ * (2 * (u : ZMod p) ^ 2) := by rw [hpr]
          _ = ((2 : ZMod p)⁻¹ * 2) * (u : ZMod p) ^ 2 := by ring
          _ = (u : ZMod p) ^ 2 := by rw [ZMod.inv_mul_of_unit _ hu2, one_mul]
      exact hnr ⟨(u : ZMod p), by rw [← sq, hmul]⟩
    · rw [coeff_ramanujanPhi_eq_zero (ZMod p) hsq, mul_zero]
  · rfl

end DissectionVanishing

/-! ### Congruences Modulo $3$ (Section 5, Theorem 1.7) -/

section ModuloThree

/-- Modulo-$3$ identity for $(r, s) = (3, 6)$: $\bar{A}_{3,6}(q) \equiv f_6^4 f_3^{-4} f_{12}^{-1}
\pmod 3$, lying in $\mathbb{F}_3\llbracket q^3\rrbracket$. -/
theorem overcoloredSeries_three_six_zmod3 :
    overcoloredSeries (ZMod 3) 3 6 =
      expand 3 (NeZero.ne 3)
        (eulerPow (ZMod 3) 2 (NeZero.ne 2) 4 * eulerPow (ZMod 3) 1 one_ne_zero (-4) *
          eulerPow (ZMod 3) 4 (NeZero.ne 4) (-1)) := by
  rw [overcoloredSeries_eq_eulerPow,
    show 3 * ((6 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) = 4 * ((3 : ℕ) : ℤ) by decide,
    show -2 * ((6 : ℕ) : ℤ) = -4 * ((3 : ℕ) : ℤ) by decide,
    show ((3 : ℕ) : ℤ) - ((6 : ℕ) : ℤ) = -1 * ((3 : ℕ) : ℤ) by decide,
    eulerPow_mul_prime_zmod Nat.prime_three (NeZero.ne 2) 4,
    eulerPow_mul_prime_zmod Nat.prime_three one_ne_zero (-4),
    eulerPow_mul_prime_zmod Nat.prime_three (NeZero.ne 4) (-1),
    map_mul, map_mul]

/-- Base congruence $\bar{a}_{3,6}(3m + 1) \equiv 0 \pmod 3$ for all $m \ge 0$. -/
theorem overcoloredCount_three_six_three_mul_add_one_modEq (m : ℕ) :
    (overcoloredCount 3 6 (3 * m + 1) : ℤ) ≡ 0 [ZMOD 3] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_zmod_eq_zero (d := 3) (m := 3) (r := 1) ?_ m
  rw [map_overcoloredSeries, overcoloredSeries_three_six_zmod3]
  exact dissect_expand_of_pos_of_lt (R := ZMod 3) (m := 3) (r := 1) (NeZero.ne 3) one_pos
    (by decide) _

/-- Base congruence $\bar{a}_{3,6}(3m + 2) \equiv 0 \pmod 3$ for all $m \ge 0$. -/
theorem overcoloredCount_three_six_three_mul_add_two_modEq (m : ℕ) :
    (overcoloredCount 3 6 (3 * m + 2) : ℤ) ≡ 0 [ZMOD 3] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_zmod_eq_zero (d := 3) (m := 3) (r := 2) ?_ m
  rw [map_overcoloredSeries, overcoloredSeries_three_six_zmod3]
  exact dissect_expand_of_pos_of_lt (R := ZMod 3) (m := 3) (r := 2) (NeZero.ne 3) (by decide)
    (by decide) _

/-- Modulo-$3$ identity for $(r, s) = (5, 1)$:
$\bar{A}_{5,1}(q) \equiv \phi(q) f_6^{-4} f_{12}^2 \pmod 3$. -/
theorem overcoloredSeries_five_one_zmod3 :
    overcoloredSeries (ZMod 3) 5 1 =
      ramanujanPhi (ZMod 3) *
        expand 3 (NeZero.ne 3)
          (eulerPow (ZMod 3) 2 (NeZero.ne 2) (-4) * eulerPow (ZMod 3) 4 (NeZero.ne 4) 2) := by
  rw [overcoloredSeries_eq_eulerPow, ramanujanPhi_eq_eulerPow,
    show 3 * ((1 : ℕ) : ℤ) - 2 * ((5 : ℕ) : ℤ) = 5 + (-4) * ((3 : ℕ) : ℤ) by decide,
    show -2 * ((1 : ℕ) : ℤ) = -2 by decide,
    show ((5 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = -2 + 2 * ((3 : ℕ) : ℤ) by decide,
    eulerPow_add, eulerPow_add,
    eulerPow_mul_prime_zmod Nat.prime_three (NeZero.ne 2) (-4),
    eulerPow_mul_prime_zmod Nat.prime_three (NeZero.ne 4) 2,
    map_mul]
  ring

/-- Base congruence $\bar{a}_{5,1}(3m + 2) \equiv 0 \pmod 3$ for all $m \ge 0$. -/
theorem overcoloredCount_five_one_three_mul_add_two_modEq (m : ℕ) :
    (overcoloredCount 5 1 (3 * m + 2) : ℤ) ≡ 0 [ZMOD 3] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_zmod_eq_zero (d := 3) ?_ m
  rw [map_overcoloredSeries, overcoloredSeries_five_one_zmod3,
    dissect_mul_expand (NeZero.ne 3) (by decide : 2 < 3),
    dissect_ramanujanPhi_eq_zero (p := 3) (r := 2) (by decide), zero_mul]

/-- Base counterexample for the misprinted `3n + 1` congruence: $\bar{a}_{5,1}(1) \equiv 2
\not\equiv 0 \pmod 3$. -/
theorem overcoloredCount_five_one_one_not_modEq :
    ¬ ((overcoloredCount 5 1 1 : ℤ) ≡ 0 [ZMOD 3]) := by
  intro hmod
  change (overcoloredCount 5 1 1 : ℤ) ≡ 0 [ZMOD ((3 : ℕ) : ℤ)] at hmod
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_natCast,
    ← coeff_overcoloredSeries (ZMod 3) 5 1 1] at hmod
  have h2 : coeff 1 (overcoloredSeries (ZMod 3) 5 1) = (2 : ZMod 3) := by
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [overcoloredSeries_five_one_zmod3, coeff_mul, hant, Finset.sum_pair (by decide)]
    have hc0 : coeff 0
        (expand 3 (NeZero.ne 3)
          (eulerPow (ZMod 3) 2 (NeZero.ne 2) (-4) * eulerPow (ZMod 3) 4 (NeZero.ne 4) 2)) =
        1 := by
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, map_mul,
        constantCoeff_eulerPow, constantCoeff_eulerPow, mul_one]
    have hc1 : coeff 1
        (expand 3 (NeZero.ne 3)
          (eulerPow (ZMod 3) 2 (NeZero.ne 2) (-4) * eulerPow (ZMod 3) 4 (NeZero.ne 4) 2)) =
        0 :=
      coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by decide)
    have hphi1 : coeff 1 (ramanujanPhi (ZMod 3)) = (2 : ZMod 3) := by
      simpa only [one_pow] using coeff_ramanujanPhi_sq (ZMod 3) one_ne_zero
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_ramanujanPhi, hc0, hc1, hphi1,
      mul_zero, mul_one, zero_add]
  rw [h2] at hmod
  exact (by decide : (2 : ZMod 3) ≠ 0) hmod

/-- Disproof of the un-repaired `3n + 1` congruence for parameters `(3(k - j) + 5, 3k + 1)`,
witnessed at $k = j = n = 0$ by `overcoloredCount_five_one_one_not_modEq`. -/
theorem overcoloredCount_five_one_mod_three_one_false :
    ¬ (∀ {k j n : ℕ}, j ≤ k →
      (overcoloredCount (3 * (k - j) + 5) (3 * k + 1) (3 * n + 1) : ℤ) ≡ 0 [ZMOD 3]) := by
  intro h
  exact overcoloredCount_five_one_one_not_modEq (h (k := 0) (j := 0) (n := 0) le_rfl)

/-- Shifted congruence modulo $3$ at index $3n + 1$: for all $j \le k$ and $n \ge 0$,
$\bar{a}_{3(k-j)+3, 3k+6}(3n + 1) \equiv 0 \pmod 3$. -/
theorem overcoloredCount_mod_three_one {k j n : ℕ} (hjk : j ≤ k) :
    (overcoloredCount (3 * (k - j) + 3) (3 * k + 6) (3 * n + 1) : ℤ) ≡ 0 [ZMOD 3] := by
  have h := overcoloredCount_prime_shift_modEq (p := 3) (lam := 1) (C := 1) (r₀ := 3) (s₀ := 6)
    Nat.prime_three le_rfl (by decide) hjk
    overcoloredCount_three_six_three_mul_add_one_modEq n
  simpa only [pow_one, Nat.cast_ofNat] using h

/-- Shifted congruence modulo $3$ at index $3n + 2$: for all $j \le k$ and $n \ge 0$,
$\bar{a}_{3(k-j)+3, 3k+6}(3n + 2) \equiv 0 \pmod 3$. -/
theorem overcoloredCount_mod_three_two {k j n : ℕ} (hjk : j ≤ k) :
    (overcoloredCount (3 * (k - j) + 3) (3 * k + 6) (3 * n + 2) : ℤ) ≡ 0 [ZMOD 3] := by
  have h := overcoloredCount_prime_shift_modEq (p := 3) (lam := 1) (C := 2) (r₀ := 3) (s₀ := 6)
    Nat.prime_three le_rfl (by decide) hjk
    overcoloredCount_three_six_three_mul_add_two_modEq n
  simpa only [pow_one, Nat.cast_ofNat] using h

/-- Repaired shifted congruence modulo $3$ at index $3n + 2$: for all $j \le k$ and $n \ge 0$,
$\bar{a}_{3(k-j)+5, 3k+1}(3n + 2) \equiv 0 \pmod 3$. -/
theorem overcoloredCount_five_one_mod_three_two {k j n : ℕ} (hjk : j ≤ k) :
    (overcoloredCount (3 * (k - j) + 5) (3 * k + 1) (3 * n + 2) : ℤ) ≡ 0 [ZMOD 3] := by
  have h := overcoloredCount_prime_shift_modEq (p := 3) (lam := 1) (C := 2) (r₀ := 5) (s₀ := 1)
    Nat.prime_three le_rfl (by decide) hjk
    overcoloredCount_five_one_three_mul_add_two_modEq n
  simpa only [pow_one, Nat.cast_ofNat] using h

end ModuloThree

/-! ### Congruences Modulo Odd Primes $p \ge 3$ (Section 5, Theorem 1.8) -/

section ModuloOddPrime

/-- Modulo-$p$ identity for $(r, s) = (p - 1, p + 1)$:
$\bar{A}_{p-1, p+1}(q) \equiv \phi(q) \cdot (f_2 f_1^{-2})(q^p) \pmod p$. -/
theorem overcoloredSeries_prime_sub_add_zmod {p : ℕ} (hp : p.Prime) :
    overcoloredSeries (ZMod p) (p - 1) (p + 1) =
      ramanujanPhi (ZMod p) *
        expand p hp.ne_zero
          (eulerPow (ZMod p) 2 (NeZero.ne 2) 1 * eulerPow (ZMod p) 1 one_ne_zero (-2)) := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [overcoloredSeries_eq_eulerPow, ramanujanPhi_eq_eulerPow]
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp1
  have hz2 : 3 * ((p + 1 : ℕ) : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) = 5 + 1 * (p : ℤ) := by
    push_cast
    rw [hsub]
    ring
  have hz1 : -2 * ((p + 1 : ℕ) : ℤ) = -2 + (-2) * (p : ℤ) := by
    push_cast
    ring
  have hz4 : ((p - 1 : ℕ) : ℤ) - ((p + 1 : ℕ) : ℤ) = -2 := by
    push_cast
    rw [hsub]
    ring
  rw [hz2, hz1, hz4, eulerPow_add, eulerPow_add,
    eulerPow_mul_prime_zmod hp (NeZero.ne 2) 1,
    eulerPow_mul_prime_zmod hp one_ne_zero (-2),
    map_mul]
  ring

/-- Base congruence $\bar{a}_{p-1, p+1}(pm + r) \equiv 0 \pmod p$ whenever $p \ge 3$ is prime,
$r \le p - 1$, and $r$ is a quadratic non-residue modulo $p$. -/
theorem overcoloredCount_prime_sub_add_modEq {p r m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hrp : r ≤ p - 1) (hnr : ¬ IsSquare (r : ZMod p)) :
    (overcoloredCount (p - 1) (p + 1) (p * m + r) : ℤ) ≡ 0 [ZMOD (p : ℕ)] := by
  have hp1 : 1 ≤ p := le_trans (by decide) hp3
  have hrlt : r < p := Nat.lt_of_le_of_lt hrp (Nat.sub_lt hp1 one_pos)
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_zmod_eq_zero ?_ m
  rw [map_overcoloredSeries, overcoloredSeries_prime_sub_add_zmod hp,
    dissect_mul_expand hp.ne_zero hrlt, dissect_ramanujanPhi_eq_zero hnr, zero_mul]

/-- Modulo-$p$ identity for $(r, s) = (p - 1, p)$:
$\bar{A}_{p-1, p}(q) \equiv \phi(-q^2) \cdot (f_2 f_1^{-2})(q^p) \pmod p$. -/
theorem overcoloredSeries_prime_sub_zmod {p : ℕ} (hp : p.Prime) :
    overcoloredSeries (ZMod p) (p - 1) p =
      expand 2 (NeZero.ne 2) (rescale (-1 : ZMod p) (ramanujanPhi (ZMod p))) *
        expand p hp.ne_zero
          (eulerPow (ZMod p) 2 (NeZero.ne 2) 1 * eulerPow (ZMod p) 1 one_ne_zero (-2)) := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [overcoloredSeries_eq_eulerPow, ramanujanPhi_rescale_neg_one_eq_eulerPow, map_mul,
    expand_eulerPow, expand_eulerPow,
    eulerPow_congr_index (mul_ne_zero (NeZero.ne 2) one_ne_zero) (NeZero.ne 2) (mul_one 2),
    eulerPow_congr_index (mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)) (NeZero.ne 4) rfl]
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp1
  have hz2 : 3 * (p : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) = 2 + 1 * (p : ℤ) := by
    rw [hsub]
    ring
  have hz1 : -2 * (p : ℤ) = (-2) * (p : ℤ) := rfl
  have hz4 : ((p - 1 : ℕ) : ℤ) - (p : ℤ) = -1 := by
    rw [hsub]
    ring
  rw [hz2, hz1, hz4, eulerPow_add,
    eulerPow_mul_prime_zmod hp (NeZero.ne 2) 1,
    eulerPow_mul_prime_zmod hp one_ne_zero (-2),
    map_mul]
  ring

/-- Base congruence $\bar{a}_{p-1, p}(pm + r) \equiv 0 \pmod p$ whenever $p \ge 3$ is prime,
$r \le p - 1$, and $2^{-1} r$ is a quadratic non-residue modulo $p$. -/
theorem overcoloredCount_prime_sub_modEq {p r m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hrp : r ≤ p - 1) (hnr : ¬ IsSquare ((2 : ZMod p)⁻¹ * (r : ZMod p))) :
    (overcoloredCount (p - 1) p (p * m + r) : ℤ) ≡ 0 [ZMOD (p : ℕ)] := by
  have hp1 : 1 ≤ p := le_trans (by decide) hp3
  have hrlt : r < p := Nat.lt_of_le_of_lt hrp (Nat.sub_lt hp1 one_pos)
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_zmod_eq_zero ?_ m
  rw [map_overcoloredSeries, overcoloredSeries_prime_sub_zmod hp,
    dissect_mul_expand hp.ne_zero hrlt,
    dissect_expand_two_rescale_neg_one_ramanujanPhi_eq_zero hp hp3 hnr, zero_mul]

/-- Infinite family of congruences modulo odd primes $p \ge 3$ for quadratic non-residues $r$
($r \le p - 1$, where $1 \le r$ is implied by the non-residue condition since $0$ is a square
modulo $p$): for all $j \le k$ and $n \ge 0$,
$\bar{a}_{p(k-j)+(p-1), pk+(p+1)}(pn + r) \equiv 0 \pmod p$. -/
theorem overcoloredCount_mod_prime_of_not_isSquare {p k j r n : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hjk : j ≤ k) (hrp : r ≤ p - 1)
    (hnr : ¬ IsSquare (r : ZMod p)) :
    (overcoloredCount (p * (k - j) + (p - 1)) (p * k + (p + 1)) (p * n + r) : ℤ) ≡
      0 [ZMOD (p : ℕ)] := by
  have hrp' : r ≤ p ^ 1 - 1 := by simpa only [pow_one] using hrp
  have h := overcoloredCount_prime_shift_modEq (p := p) (lam := 1) (C := r)
    (r₀ := p - 1) (s₀ := p + 1) hp le_rfl hrp' hjk
    (fun m ↦ by simpa only [pow_one] using overcoloredCount_prime_sub_add_modEq hp hp3 hrp hnr) n
  simpa only [pow_one] using h

/-- Infinite family of congruences modulo odd primes $p \ge 3$ when $2^{-1} r$ is a quadratic
non-residue modulo $p$ ($r \le p - 1$, where $1 \le r$ is implied by the non-residue condition
since $0$ is a square modulo $p$): for all $j \le k$ and $n \ge 0$,
$\bar{a}_{p(k-j)+(p-1), pk+p}(pn + r) \equiv 0 \pmod p$. -/
theorem overcoloredCount_mod_prime_of_not_isSquare_inv_two_mul {p k j r n : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hjk : j ≤ k) (hrp : r ≤ p - 1)
    (hnr : ¬ IsSquare ((2 : ZMod p)⁻¹ * (r : ZMod p))) :
    (overcoloredCount (p * (k - j) + (p - 1)) (p * k + p) (p * n + r) : ℤ) ≡
      0 [ZMOD (p : ℕ)] := by
  have hrp' : r ≤ p ^ 1 - 1 := by simpa only [pow_one] using hrp
  have h := overcoloredCount_prime_shift_modEq (p := p) (lam := 1) (C := r)
    (r₀ := p - 1) (s₀ := p) hp le_rfl hrp' hjk
    (fun m ↦ by simpa only [pow_one] using overcoloredCount_prime_sub_modEq hp hp3 hrp hnr) n
  simpa only [pow_one] using h

/-- Non-vacuity witness at $p = 5$, $r = 2$: $2$ is a quadratic non-residue modulo $5$, yielding
$\bar{a}_{5(k-j)+4, 5k+6}(5n + 2) \equiv 0 \pmod 5$ for all $j \le k$ and $n \ge 0$. -/
theorem overcoloredCount_mod_five_two_witness {k j n : ℕ} (hjk : j ≤ k) :
    (overcoloredCount (5 * (k - j) + 4) (5 * k + 6) (5 * n + 2) : ℤ) ≡ 0 [ZMOD 5] :=
  overcoloredCount_mod_prime_of_not_isSquare (p := 5) (r := 2) (by decide) (by decide) hjk
    (by decide) (by decide)

/-- Non-vacuity witness at $p = 5$, $r = 1$: $2^{-1} \cdot 1 \equiv 3 \pmod 5$ is a quadratic
non-residue modulo $5$, yielding $\bar{a}_{5(k-j)+4, 5k+5}(5n + 1) \equiv 0 \pmod 5$ for all
$j \le k$ and $n \ge 0$. -/
theorem overcoloredCount_mod_five_one_witness {k j n : ℕ} (hjk : j ≤ k) :
    (overcoloredCount (5 * (k - j) + 4) (5 * k + 5) (5 * n + 1) : ℤ) ≡ 0 [ZMOD 5] := by
  have hu2 : IsUnit (2 : ZMod 5) := by
    have hu := (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hu
  have hmul : (2 : ZMod 5)⁻¹ * (1 : ZMod 5) = (3 : ZMod 5) := by
    calc (2 : ZMod 5)⁻¹ * (1 : ZMod 5)
        = (2 : ZMod 5)⁻¹ * ((2 : ZMod 5) * 3) := by rw [show (2 : ZMod 5) * 3 = 1 by decide]
      _ = ((2 : ZMod 5)⁻¹ * 2) * 3 := by ring
      _ = 3 := by rw [ZMod.inv_mul_of_unit _ hu2, one_mul]
  have hnr : ¬ IsSquare ((2 : ZMod 5)⁻¹ * (1 : ZMod 5)) := by
    rw [hmul]
    decide
  exact overcoloredCount_mod_prime_of_not_isSquare_inv_two_mul (p := 5) (r := 1) (by decide)
    (by decide) hjk (by decide) hnr

end ModuloOddPrime

end Papers.arxiv_2603_01669
