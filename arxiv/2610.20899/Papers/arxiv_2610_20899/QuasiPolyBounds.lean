module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.NumberTheory.Denumerant.Popoviciu
public import Papers.arxiv_2610_20899.ProjectionBounds

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Polynomial Denumerant Bounds, Minimal Period, and Sharpness

This module formalizes the closed-form rational lower and upper bounds for ternary denumerants
`Nat.denumerant ![a, b, c] n`, the uniform `(a + b) / 4` gap bound, the explicit constituent
polynomials witnessing quasi-polynomiality of period `a * b * c`, the exact minimal eventual
quasi-period `a * b * c` when `a.Coprime b`, and sharpness together with the quadratic closed form
at multiples of `a * b * c` from Section `\label{subsec:bounds}` and Theorem `\label{thm:C}` of
Aldrich, Gulbrandsen, and Keddy (`arXiv:2610.20899`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_20899.denumerant_fin_three_popoviciu_decomp`: exact decomposition of
  `(Nat.denumerant ![a, b, c] n : ℚ)` into `denumerantBoundN a b c n` minus two modular-residue
  sums when `a.Coprime b`.
- `Papers.arxiv_2610_20899.denumerantLowerBound_le`,
  `Papers.arxiv_2610_20899.le_denumerantUpperBound`,
  `Papers.arxiv_2610_20899.denumerantBoundGap_le`: lower, upper, and uniform gap bounds for
  pairwise coprime positive weights.
- `Papers.arxiv_2610_20899.isQuasiPolynomialOfPeriod_denumerantUpperBound`,
  `Papers.arxiv_2610_20899.isQuasiPolynomialOfPeriod_denumerantLowerBound`,
  `Papers.arxiv_2610_20899.minEventualQuasiPeriod_denumerantUpperBound`,
  `Papers.arxiv_2610_20899.minEventualQuasiPeriod_denumerantLowerBound`: quasi-polynomiality of
  period `a * b * c` and exact minimal eventual quasi-period `a * b * c`.
- `Papers.arxiv_2610_20899.denumerantUpperBound_mul_eq_denumerant`,
  `Papers.arxiv_2610_20899.denumerantUpperBound_mul_eq`: sharpness and quadratic evaluation at
  `k * (a * b * c)`.

## Source correspondence

`main.tex` (`arXiv:2610.20899`), Theorem `\label{thm:C}`
(`L102-109`) and Section `\label{subsec:bounds}` (`L716-799`).

## Formalization Notes

- In the proof of Theorem `\label{thm:C}` (`L737`, `L749`), the quotients `q` and `q'` are written
  as strictly positive; the argument holds for all nonnegative quotients (including `q = 0`,
  `n = 0`).
-/

public section

namespace Papers.arxiv_2610_20899

/-! ### Section 1: Popoviciu Decomposition and Rational Bounds -/

private lemma sum_range_cast_rat (k : ℕ) :
    ∑ i ∈ Finset.range k, (i : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_mul_rat (f : ℕ → ℚ) (q d : ℕ) :
    ∑ i ∈ Finset.range (q * d), f i =
      ∑ j ∈ Finset.range q, ∑ t ∈ Finset.range d, f (j * d + t) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_range_emod_split (n c d : ℕ) (hd : 0 < d) (hcd : d.Coprime c)
    {γ : ℤ} (hγ : IsCoprime γ d) :
    ∑ i ∈ Finset.range (n / c + 1),
        (((γ * ((n : ℤ) - (i : ℤ) * c)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ) =
      ((d : ℚ) - 1) / 2 * ((n / (d * c) : ℕ) : ℚ) +
        (∑ t ∈ Finset.range (n / c % d + 1),
          (((γ * ((n : ℤ) - ((n / (d * c) * d + t : ℕ) : ℤ) * c)) % (d : ℤ) : ℤ) : ℚ)) /
          (d : ℚ) := by
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  set m := n / c
  set q := n / (d * c)
  set r := m % d
  have hq_eq : q = m / d := by
    rw [show q = n / (c * d) by simp [q, mul_comm], Nat.div_div_eq_div_mul]
  have hm_eq : m + 1 = q * d + (r + 1) := by
    have hdiv := Nat.div_add_mod m d
    rw [← hq_eq, mul_comm d q] at hdiv
    omega
  have hcop_s : IsCoprime (-(γ * (c : ℤ))) (d : ℤ) :=
    (hγ.mul_left (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcd.symm))).neg_left
  have hblock : ∀ j : ℕ,
      ∑ t ∈ Finset.range d,
          (((γ * ((n : ℤ) - ((j * d + t : ℕ) : ℤ) * c)) % (d : ℤ) : ℤ) : ℚ) =
        (d : ℚ) * ((d : ℚ) - 1) / 2 := fun j ↦ by
    have hcong : ∀ t : ℕ,
        (γ * ((n : ℤ) - ((j * d + t : ℕ) : ℤ) * c)) % (d : ℤ) =
          (γ * (n : ℤ) + (t : ℤ) * (-(γ * (c : ℤ)))) % (d : ℤ) := fun t ↦ by
      refine Int.ModEq.eq (Int.modEq_iff_dvd.mpr ⟨γ * (j : ℤ) * (c : ℤ), ?_⟩)
      push_cast; ring
    simp_rw [hcong]
    exact Int.sum_emod_coprime_period_rat hd (γ * (n : ℤ)) (-(γ * (c : ℤ))) hcop_s
  rw [← Finset.sum_div, hm_eq, Finset.sum_range_add, sum_range_mul_rat]
  simp_rw [hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [add_div]
  congr 1
  field_simp [hd_ne]

private lemma sum_range_emod_bounds (n c d : ℕ) (hd : 0 < d) (hcd : d.Coprime c)
    {γ : ℤ} (hγ : IsCoprime γ d) :
    ((d : ℚ) - 1) / 2 * ((n / (d * c) : ℕ) : ℚ) +
        ((n / c % d : ℕ) : ℚ) * (((n / c % d : ℕ) : ℚ) + 1) / (2 * (d : ℚ)) ≤
      ∑ i ∈ Finset.range (n / c + 1),
        (((γ * ((n : ℤ) - (i : ℤ) * c)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ) ∧
    ∑ i ∈ Finset.range (n / c + 1),
        (((γ * ((n : ℤ) - (i : ℤ) * c)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ) ≤
      ((d : ℚ) - 1) / 2 * ((n / (d * c) : ℕ) : ℚ) +
        (((n / c % d : ℕ) : ℚ) + 1) * (2 * (d : ℚ) - ((n / c % d : ℕ) : ℚ) - 2) /
          (2 * (d : ℚ)) := by
  have hd_pos : (0 : ℚ) < d := by exact_mod_cast hd
  have hcop_s : IsCoprime (-(γ * (c : ℤ))) (d : ℤ) :=
    (hγ.mul_left (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcd.symm))).neg_left
  set r := n / c % d
  set q := n / (d * c)
  have hb := Int.sum_emod_coprime_partial_bounds d r (Nat.mod_lt _ hd)
    (γ * ((n : ℤ) - ((q * d : ℕ) : ℤ) * c)) (-(γ * (c : ℤ))) hcop_s
  have hrem_eq : ∑ t ∈ Finset.range (r + 1),
      (((γ * ((n : ℤ) - ((q * d + t : ℕ) : ℤ) * c)) % (d : ℤ) : ℤ) : ℚ) =
      ∑ t ∈ Finset.range (r + 1),
        (((γ * ((n : ℤ) - ((q * d : ℕ) : ℤ) * c) + (t : ℤ) * (-(γ * (c : ℤ)))) %
          (d : ℤ) : ℤ) : ℚ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 2; push_cast; ring
  rw [sum_range_emod_split n c d hd hcd hγ, hrem_eq]
  have hb1 : (r : ℚ) * ((r : ℚ) + 1) / 2 ≤
      ∑ t ∈ Finset.range (r + 1),
        (((γ * ((n : ℤ) - ((q * d : ℕ) : ℤ) * c) + (t : ℤ) * (-(γ * (c : ℤ)))) %
          (d : ℤ) : ℤ) : ℚ) := by
    convert hb.1 using 1; push_cast; ring
  have hb2 : ∑ t ∈ Finset.range (r + 1),
        (((γ * ((n : ℤ) - ((q * d : ℕ) : ℤ) * c) + (t : ℤ) * (-(γ * (c : ℤ)))) %
          (d : ℤ) : ℤ) : ℚ) ≤
      ((r : ℚ) + 1) * (2 * (d : ℚ) - (r : ℚ) - 2) / 2 := by
    convert hb.2 using 1; push_cast; ring
  have hdiv1 := div_le_div_of_nonneg_right hb1 hd_pos.le
  have hdiv2 := div_le_div_of_nonneg_right hb2 hd_pos.le
  rw [div_div] at hdiv1 hdiv2
  dsimp only [q, r] at hdiv1 hdiv2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Popoviciu decomposition of `(Nat.denumerant ![a, b, c] n : ℚ)` for `0 < a, b, c` with
`a.Coprime b`: expresses the ternary denumerant as `denumerantBoundN a b c n` minus the modular
residue sums modulo `a` and `b`. -/
theorem denumerant_fin_three_popoviciu_decomp {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hcop : a.Coprime b) {β α : ℤ}
    (hβ : β * (b : ℤ) ≡ 1 [ZMOD (a : ℤ)]) (hα : α * (a : ℤ) ≡ 1 [ZMOD (b : ℤ)]) (n : ℕ) :
    (Nat.denumerant ![a, b, c] n : ℚ) =
      denumerantBoundN a b c n -
        ∑ i ∈ Finset.range (n / c + 1),
          (((β * ((n : ℤ) - (i : ℤ) * c)) % (a : ℤ) : ℤ) : ℚ) / (a : ℚ) -
        ∑ i ∈ Finset.range (n / c + 1),
          (((α * ((n : ℤ) - (i : ℤ) * c)) % (b : ℤ) : ℤ) : ℚ) / (b : ℚ) := by
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Nat.denumerant_fin_three_eq_sum a b hc n, Nat.cast_sum]
  have hterm : ∀ i ∈ Finset.range (n / c + 1),
      (Nat.denumerant ![a, b] (n - i * c : ℕ) : ℚ) =
        (((n : ℚ) - (i : ℚ) * c) / ((a * b : ℕ) : ℚ) + 1) -
          (((β * ((n : ℤ) - (i : ℤ) * c)) % (a : ℤ) : ℤ) : ℚ) / (a : ℚ) -
          (((α * ((n : ℤ) - (i : ℤ) * c)) % (b : ℤ) : ℤ) : ℚ) / (b : ℚ) := fun i hi ↦ by
    have hle : i * c ≤ n :=
      (Nat.le_div_iff_mul_le hc).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hgcd : Nat.gcd a b = 1 := hcop
    have hp := Nat.denumerant_pair_eq_popoviciu_rat ha hb (n := n - i * c)
      (by simp [hgcd]) (by simpa [hgcd] using hβ) (by simpa [hgcd] using hα)
    have hcast_q : ((n - i * c : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) * c := by
      have hcast_n : ((n - i * c + i * c : ℕ) : ℚ) = (n : ℚ) := by rw [Nat.sub_add_cancel hle]
      push_cast at hcast_n; linarith
    have hcast_z : ((n - i * c : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) * c := by omega
    rw [hp, hgcd, mul_one, hcast_q, hcast_z]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1; congr 1
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_range, ← Finset.sum_mul,
    sum_range_cast_rat, nsmul_eq_mul, nsmul_eq_mul, denumerantBoundN_def]
  have hm_eq : (n : ℚ) = ((n / c : ℕ) : ℚ) * (c : ℚ) + ((n % c : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod' n c).symm
  rw [hm_eq]
  push_cast
  field_simp [ha_ne, hb_ne]
  ring

private lemma popoviciu_inverses_coprime {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) :
    ∃ β α : ℤ,
      β * (b : ℤ) ≡ 1 [ZMOD (a : ℤ)] ∧ α * (a : ℤ) ≡ 1 [ZMOD (b : ℤ)] ∧
      IsCoprime β (a : ℤ) ∧ IsCoprime α (b : ℤ) := by
  obtain ⟨β, α, hβ, hα⟩ := Nat.exists_popoviciu_inverses (a := a) (b := b) (Or.inl ha)
  have hgcd : Nat.gcd a b = 1 := hcop
  simp only [hgcd, Nat.div_one] at hβ hα
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hβ.symm
  obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp hα.symm
  exact ⟨β, α, hβ, hα, ⟨(b : ℤ), -k, by linarith⟩, ⟨(a : ℤ), -l, by linarith⟩⟩

/-- Rational lower bound for ternary denumerants: for pairwise coprime positive integers `a, b, c`
and all `n : ℕ`, `denumerantLowerBound a b c n ≤ (Nat.denumerant ![a, b, c] n : ℚ)`. -/
theorem denumerantLowerBound_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) (n : ℕ) :
    denumerantLowerBound a b c n ≤ (Nat.denumerant ![a, b, c] n : ℚ) := by
  obtain ⟨β, α, hβ, hα, hβ_cop, hα_cop⟩ := popoviciu_inverses_coprime ha hab
  rw [denumerant_fin_three_popoviciu_decomp ha hb hc hab hβ hα n, denumerantLowerBound_def]
  have ha_b := (sum_range_emod_bounds n c a ha hac hβ_cop).2
  have hb_b := (sum_range_emod_bounds n c b hb hbc hα_cop).2
  linarith

/-- Rational upper bound for ternary denumerants: for pairwise coprime positive integers `a, b, c`
and all `n : ℕ`, `(Nat.denumerant ![a, b, c] n : ℚ) ≤ denumerantUpperBound a b c n`. -/
theorem le_denumerantUpperBound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) (n : ℕ) :
    (Nat.denumerant ![a, b, c] n : ℚ) ≤ denumerantUpperBound a b c n := by
  obtain ⟨β, α, hβ, hα, hβ_cop, hα_cop⟩ := popoviciu_inverses_coprime ha hab
  rw [denumerant_fin_three_popoviciu_decomp ha hb hc hab hβ hα n, denumerantUpperBound_def]
  have ha_b := (sum_range_emod_bounds n c a ha hac hβ_cop).1
  have hb_b := (sum_range_emod_bounds n c b hb hbc hα_cop).1
  linarith

/-- Uniform gap bound between the upper and lower ternary denumerant bounds: for all `0 < a, b` and
`c, n : ℕ`, `denumerantBoundGap a b c n ≤ ((a + b : ℕ) : ℚ) / 4`. -/
theorem denumerantBoundGap_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c n : ℕ) :
    denumerantBoundGap a b c n ≤ ((a + b : ℕ) : ℚ) / 4 := by
  have ha_pos : (0 : ℚ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
  set ra : ℚ := ((n / c % a : ℕ) : ℚ)
  set rb : ℚ := ((n / c % b : ℕ) : ℚ)
  have h1 : (ra + 1) * ((a : ℚ) - ra - 1) / (a : ℚ) ≤ (a : ℚ) / 4 := by
    rw [div_le_div_iff₀ ha_pos (by norm_num)]
    nlinarith [sq_nonneg ((a : ℚ) - 2 * (ra + 1))]
  have h2 : (rb + 1) * ((b : ℚ) - rb - 1) / (b : ℚ) ≤ (b : ℚ) / 4 := by
    rw [div_le_div_iff₀ hb_pos (by norm_num)]
    nlinarith [sq_nonneg ((b : ℚ) - 2 * (rb + 1))]
  rw [denumerantBoundGap_eq ha hb c n]
  push_cast; linarith

/-! ### Section 2: Explicit Constituent Polynomials and Minimal Period -/

private noncomputable def boundNPoly (a b c x : ℕ) : Polynomial ℚ :=
  ((Polynomial.X - Polynomial.C (x : ℚ)) * Polynomial.C ((c : ℚ)⁻¹) + 1) *
    ((Polynomial.X + Polynomial.C (x : ℚ)) * Polynomial.C ((2 * (a : ℚ) * (b : ℚ))⁻¹) + 1)

private noncomputable def corrPoly (d c r x : ℕ) (pen : ℚ) : Polynomial ℚ :=
  Polynomial.C (((d : ℚ) - 1) / 2 * ((d * c : ℕ) : ℚ)⁻¹) *
      (Polynomial.X - Polynomial.C (((r * c + x : ℕ) : ℚ))) +
    Polynomial.C pen

private noncomputable def upperConstituent (a b c : ℕ) (r : Fin (a * b * c)) : Polynomial ℚ :=
  boundNPoly a b c (r.val % c) -
    corrPoly a c (r.val / c % a) (r.val % c)
      (((r.val / c % a : ℕ) : ℚ) * (((r.val / c % a : ℕ) : ℚ) + 1) / (2 * (a : ℚ))) -
    corrPoly b c (r.val / c % b) (r.val % c)
      (((r.val / c % b : ℕ) : ℚ) * (((r.val / c % b : ℕ) : ℚ) + 1) / (2 * (b : ℚ)))

private noncomputable def lowerConstituent (a b c : ℕ) (r : Fin (a * b * c)) : Polynomial ℚ :=
  boundNPoly a b c (r.val % c) -
    corrPoly a c (r.val / c % a) (r.val % c)
      ((((r.val / c % a : ℕ) : ℚ) + 1) * (2 * (a : ℚ) - ((r.val / c % a : ℕ) : ℚ) - 2) /
        (2 * (a : ℚ))) -
    corrPoly b c (r.val / c % b) (r.val % c)
      ((((r.val / c % b : ℕ) : ℚ) + 1) * (2 * (b : ℚ) - ((r.val / c % b : ℕ) : ℚ) - 2) /
        (2 * (b : ℚ)))

private lemma mod_mul_c_eq {d e c : ℕ} (hd : 0 < d) (hc : 0 < c) (n : ℕ) :
    n % (d * c) = n % (d * e * c) / c % d * c + n % (d * e * c) % c := by
  have h1 : n % (d * e * c) % c = n % c := Nat.mod_mod_of_dvd n ⟨d * e, by ring⟩
  have hmod : n % (d * c) = n % (d * e * c) % (d * c) :=
    (Nat.mod_mod_of_dvd n ⟨e, by ring⟩).symm
  rw [hmod]
  have hdiv_r := Nat.div_add_mod (n % (d * e * c)) c
  have hdiv_qd := Nat.div_add_mod (n % (d * e * c) / c) d
  have hlt : n % (d * e * c) / c % d * c + n % (d * e * c) % c < d * c := by
    have hm1 : n % (d * e * c) / c % d + 1 ≤ d := Nat.mod_lt _ hd
    have hm2 : n % (d * e * c) % c < c := Nat.mod_lt _ hc
    nlinarith
  have hdecomp : n % (d * e * c) =
      (n % (d * e * c) / c / d) * (d * c) +
        (n % (d * e * c) / c % d * c + n % (d * e * c) % c) := by nlinarith
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma mod_abc_div_c {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    n % (a * b * c) % c = n % c ∧
      n % (a * b * c) / c % a = n / c % a ∧
      n % (a * b * c) / c % b = n / c % b ∧
      n % (a * c) = n % (a * b * c) / c % a * c + n % (a * b * c) % c ∧
      n % (b * c) = n % (a * b * c) / c % b * c + n % (a * b * c) % c := by
  have h1 : n % (a * b * c) % c = n % c := Nat.mod_mod_of_dvd n ⟨a * b, by ring⟩
  have hdiv : n = c * (n / (a * b * c) * (a * b)) + n % (a * b * c) := by
    have := Nat.div_add_mod n (a * b * c); linarith
  have hdiv_c : n / c = n / (a * b * c) * (a * b) + n % (a * b * c) / c := by
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_div hc]
  have h2 : n % (a * b * c) / c % a = n / c % a := by
    rw [hdiv_c, show n / (a * b * c) * (a * b) = a * (n / (a * b * c) * b) by ring,
      Nat.mul_add_mod]
  have h3 : n % (a * b * c) / c % b = n / c % b := by
    rw [hdiv_c, show n / (a * b * c) * (a * b) = b * (n / (a * b * c) * a) by ring,
      Nat.mul_add_mod]
  have h4 := mod_mul_c_eq ha hc (e := b) n
  have h5 : n % (b * c) = n % (b * a * c) / c % b * c + n % (b * a * c) % c :=
    mod_mul_c_eq hb hc (e := a) n
  rw [mul_comm b a] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma eval_boundNPoly {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    (boundNPoly a b c (n % c)).eval (n : ℚ) = denumerantBoundN a b c n := by
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hdiv : (n : ℚ) = (c : ℚ) * ((n / c : ℕ) : ℚ) + ((n % c : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod n c).symm
  simp only [boundNPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, denumerantBoundN_def, hdiv]
  push_cast
  field_simp [ha_ne, hb_ne, hc_ne]
  ring

private lemma eval_corrPoly {d c : ℕ} (hd : 0 < d) (hc : 0 < c) (n r x : ℕ) (pen : ℚ)
    (hrem : n % (d * c) = r * c + x) :
    (corrPoly d c r x pen).eval (n : ℚ) =
      ((d : ℚ) - 1) / 2 * ((n / (d * c) : ℕ) : ℚ) + pen := by
  have hdc_ne : ((d * c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hd hc).ne'
  have hdiv : (n : ℚ) = ((d * c : ℕ) : ℚ) * ((n / (d * c) : ℕ) : ℚ) + ((r * c + x : ℕ) : ℚ) := by
    have h := (Nat.div_add_mod n (d * c)).symm
    rw [hrem] at h
    exact_mod_cast h
  simp only [corrPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, hdiv]
  field_simp [hdc_ne]
  ring

private lemma upperConstituent_eval {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    (upperConstituent a b c ⟨n % (a * b * c),
      Nat.mod_lt n (Nat.mul_pos (Nat.mul_pos ha hb) hc)⟩).eval (n : ℚ) =
      denumerantUpperBound a b c n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mod_abc_div_c ha hb hc n
  rw [upperConstituent, Polynomial.eval_sub, Polynomial.eval_sub, eval_corrPoly ha hc n _ _ _ h4,
    eval_corrPoly hb hc n _ _ _ h5, h1, h2, h3, eval_boundNPoly ha hb hc n,
    denumerantUpperBound_def]

private lemma lowerConstituent_eval {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    (lowerConstituent a b c ⟨n % (a * b * c),
      Nat.mod_lt n (Nat.mul_pos (Nat.mul_pos ha hb) hc)⟩).eval (n : ℚ) =
      denumerantLowerBound a b c n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mod_abc_div_c ha hb hc n
  rw [lowerConstituent, Polynomial.eval_sub, Polynomial.eval_sub, eval_corrPoly ha hc n _ _ _ h4,
    eval_corrPoly hb hc n _ _ _ h5, h1, h2, h3, eval_boundNPoly ha hb hc n,
    denumerantLowerBound_def]

/-- `denumerantUpperBound a b c` is a quasi-polynomial of period `a * b * c` for all
`0 < a, b, c`. -/
theorem isQuasiPolynomialOfPeriod_denumerantUpperBound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsQuasiPolynomialOfPeriod ℚ (a * b * c) (fun n ↦ denumerantUpperBound a b c n) := by
  exact ⟨Nat.mul_pos (Nat.mul_pos ha hb) hc, upperConstituent a b c,
    fun n ↦ (upperConstituent_eval ha hb hc n).symm⟩

/-- `denumerantLowerBound a b c` is a quasi-polynomial of period `a * b * c` for all
`0 < a, b, c`. -/
theorem isQuasiPolynomialOfPeriod_denumerantLowerBound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsQuasiPolynomialOfPeriod ℚ (a * b * c) (fun n ↦ denumerantLowerBound a b c n) := by
  exact ⟨Nat.mul_pos (Nat.mul_pos ha hb) hc, lowerConstituent a b c,
    fun n ↦ (lowerConstituent_eval ha hb hc n).symm⟩

private def fcTerm (a b c x : ℕ) : ℚ :=
  1 + (((c : ℚ) - (a : ℚ) - (b : ℚ)) * (x : ℚ) - (x : ℚ) ^ 2) /
    (2 * (a : ℚ) * (b : ℚ) * (c : ℚ))

private def huTerm (d z : ℕ) : ℚ :=
  (z : ℚ) * ((d : ℚ) - 2 - (z : ℚ)) / (2 * (d : ℚ))

private def hlTerm (d z : ℕ) : ℚ :=
  ((z : ℚ) * ((z : ℚ) + 2 - (d : ℚ)) + 2 - 2 * (d : ℚ)) / (2 * (d : ℚ))

private lemma hlTerm_eq {d : ℕ} (hd : 0 < d) (z : ℕ) :
    hlTerm d z = -huTerm d z - ((d : ℚ) - 1) / (d : ℚ) := by
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [hlTerm, huTerm]; field_simp [hd_ne]; ring

private lemma upperConstituent_coeff_zero {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (r : Fin (a * b * c)) :
    (upperConstituent a b c r).coeff 0 =
      fcTerm a b c (r.val % c) + huTerm a (r.val / c % a) + huTerm b (r.val / c % b) := by
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [upperConstituent, boundNPoly, corrPoly, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, zero_sub, zero_add, fcTerm, huTerm]
  push_cast; field_simp [ha_ne, hb_ne, hc_ne]; ring

private lemma lowerConstituent_coeff_zero {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (r : Fin (a * b * c)) :
    (lowerConstituent a b c r).coeff 0 =
      fcTerm a b c (r.val % c) + hlTerm a (r.val / c % a) + hlTerm b (r.val / c % b) := by
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [lowerConstituent, boundNPoly, corrPoly, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, zero_sub, zero_add, fcTerm, hlTerm]
  push_cast; field_simp [ha_ne, hb_ne, hc_ne]; ring

private lemma dvd_of_fcTerm_periodic {a b c T₀ : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hper : ∀ x < c, fcTerm a b c x = fcTerm a b c ((x + T₀) % c)) : c ∣ T₀ := by
  by_contra hnd
  have ht_pos : 0 < T₀ % c := Nat.pos_of_ne_zero fun h ↦ hnd (Nat.dvd_of_mod_eq_zero h)
  have ht_lt : T₀ % c < c := Nat.mod_lt T₀ hc
  set t := T₀ % c
  have habc_ne : (2 * (a : ℚ) * (b : ℚ) * (c : ℚ)) ≠ 0 := by positivity
  have h0 := hper 0 hc
  rw [zero_add] at h0
  simp only [fcTerm, Nat.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, zero_div, add_zero] at h0
  have h0_z : ((c : ℤ) - a - b) * t - (t : ℤ) ^ 2 = 0 := by
    field_simp [habc_ne] at h0
    exact_mod_cast (by linarith : (((c : ℚ) - (a : ℚ) - (b : ℚ)) * (t : ℚ) - (t : ℚ) ^ 2) = 0)
  have ht_eq : (t : ℤ) = (c : ℤ) - a - b := by
    have hmul : ((c : ℤ) - a - b - t) * t = 0 := by linarith
    have ht_z : (t : ℤ) ≠ 0 := by exact_mod_cast ht_pos.ne'
    rcases Int.mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h ht_z
  have h1c : 1 < c := by omega
  have h1t_lt : 1 + t < c := by omega
  have h1 := hper 1 h1c
  have h1mod : (1 + T₀) % c = 1 + t := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt h1c, Nat.mod_eq_of_lt h1t_lt]
  rw [h1mod] at h1
  simp only [fcTerm, Nat.cast_one, mul_one, one_pow] at h1
  have h1_z : ((c : ℤ) - a - b) - 1 =
      ((c : ℤ) - a - b) * ((1 + t : ℕ) : ℤ) - ((1 + t : ℕ) : ℤ) ^ 2 := by
    field_simp [habc_ne] at h1
    exact_mod_cast (by linarith :
      ((c : ℚ) - (a : ℚ) - (b : ℚ)) - 1 =
        ((c : ℚ) - (a : ℚ) - (b : ℚ)) * ((1 + t : ℕ) : ℚ) - ((1 + t : ℕ) : ℚ) ^ 2)
  push_cast at h1_z; rw [← ht_eq] at h1_z; nlinarith

private lemma dvd_of_huTerm_periodic {d u : ℕ} (hd : 0 < d)
    (hper : ∀ z < d, huTerm d z = huTerm d ((z + u) % d)) : d ∣ u := by
  by_contra hnd
  have ht_pos : 0 < u % d := Nat.pos_of_ne_zero fun h ↦ hnd (Nat.dvd_of_mod_eq_zero h)
  have ht_lt : u % d < d := Nat.mod_lt u hd
  set t := u % d
  have hd_ne : (2 * (d : ℚ)) ≠ 0 := by positivity
  have h0 := hper 0 hd
  rw [zero_add] at h0
  simp only [huTerm, Nat.cast_zero, zero_mul, zero_div] at h0
  have h0_z : (t : ℤ) * ((d : ℤ) - 2 - t) = 0 := by
    field_simp [hd_ne] at h0
    exact_mod_cast (by linarith : (t : ℚ) * ((d : ℚ) - 2 - (t : ℚ)) = 0)
  have ht_z : (t : ℤ) ≠ 0 := by exact_mod_cast ht_pos.ne'
  have ht_eq : (t : ℤ) = (d : ℤ) - 2 := by
    rcases Int.mul_eq_zero.mp h0_z with h | h
    · exact absurd h ht_z
    · linarith
  have hd3 : 3 ≤ d := by omega
  have h1d : 1 < d := by omega
  have h1 := hper 1 h1d
  have h1mod : (1 + u) % d = d - 1 := by
    have ht_nat : t = d - 2 := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt h1d, show u % d = t from rfl, ht_nat,
      Nat.mod_eq_of_lt (by omega : 1 + (d - 2) < d)]
    omega
  rw [h1mod] at h1
  simp only [huTerm, Nat.cast_one, one_mul] at h1
  have h1_z : (d : ℤ) - 2 - 1 = ((d - 1 : ℕ) : ℤ) * ((d : ℤ) - 2 - ((d - 1 : ℕ) : ℤ)) := by
    field_simp [hd_ne] at h1
    exact_mod_cast (by linarith :
      (d : ℚ) - 2 - 1 = ((d - 1 : ℕ) : ℚ) * ((d : ℚ) - 2 - ((d - 1 : ℕ) : ℚ)))
  zify [show 1 ≤ d by omega] at h1_z
  nlinarith

private lemma dvd_of_hlTerm_periodic {d u : ℕ} (hd : 0 < d)
    (hper : ∀ z < d, hlTerm d z = hlTerm d ((z + u) % d)) : d ∣ u := by
  refine dvd_of_huTerm_periodic hd fun z hz ↦ ?_
  have h := hper z hz
  rw [hlTerm_eq hd z, hlTerm_eq hd ((z + u) % d)] at h
  linarith

private lemma sum_range_shift_mod (M s : ℕ) (hM : 0 < M) (ψ : ℕ → ℚ) :
    ∑ y ∈ Finset.range M, ψ ((y + s) % M) = ∑ y ∈ Finset.range M, ψ y := by
  refine Finset.sum_nbij' (fun y ↦ (y + s) % M) (fun y ↦ (y + (M - s % M)) % M) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  · intro y _; exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  · intro y hy
    have hy' : y < M := Finset.mem_range.mp hy
    have hs : s % M ≤ M := (Nat.mod_lt s hM).le
    have hsum : y + s + (M - s % M) = y + (s / M + 1) * M := by
      have hd := Nat.div_add_mod' s M
      have hsub := Nat.add_sub_of_le hs
      linarith
    calc ((y + s) % M + (M - s % M)) % M
        = (y + s + (M - s % M)) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (y + (s / M + 1) * M) % M := by rw [hsum]
      _ = y % M := Nat.add_mul_mod_self_right _ _ _
      _ = y := Nat.mod_eq_of_lt hy'
  · intro y hy
    have hy' : y < M := Finset.mem_range.mp hy
    have hs : s % M ≤ M := (Nat.mod_lt s hM).le
    have hsum : y + (M - s % M) + s = y + (s / M + 1) * M := by
      have hd := Nat.div_add_mod' s M
      have hsub := Nat.add_sub_of_le hs
      linarith
    calc ((y + (M - s % M)) % M + s) % M
        = (y + (M - s % M) + s) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (y + (s / M + 1) * M) % M := by rw [hsum]
      _ = y % M := Nat.add_mul_mod_self_right _ _ _
      _ = y := Nat.mod_eq_of_lt hy'
  · intro _ _; rfl

private lemma sum_range_coprime_mul_shift_mod (M s a : ℕ) (hM : 0 < M) (hcop : a.Coprime M)
    (ψ : ℕ → ℚ) :
    ∑ j ∈ Finset.range M, ψ ((s + j * a) % M) = ∑ k ∈ Finset.range M, ψ k := by
  let g : ℕ → ℕ := fun j ↦ (s + j * a) % M
  have hinj : Set.InjOn g (Finset.range M : Set ℕ) := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
    have hj₁' : j₁ < M := Finset.mem_range.mp (Finset.mem_coe.mp hj₁)
    have hj₂' : j₂ < M := Finset.mem_range.mp (Finset.mem_coe.mp hj₂)
    have hmod : (s + j₁ * a : ℤ) ≡ (s + j₂ * a : ℤ) [ZMOD (M : ℤ)] := by
      exact_mod_cast (show (s + j₁ * a) % M = (s + j₂ * a) % M from hEq)
    have hdvd : (M : ℤ) ∣ ((j₁ : ℤ) - j₂) * a := by
      simpa [sub_mul] using Int.modEq_iff_dvd.mp hmod.symm
    have hcop_z : IsCoprime (a : ℤ) (M : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    obtain ⟨k, hk⟩ := hcop_z.symm.dvd_of_dvd_mul_right hdvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    exact_mod_cast (by linarith : (j₁ : ℤ) = j₂)
  have himg : (Finset.range M).image g = Finset.range M :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hM))
      (by rw [Finset.card_image_of_injOn hinj])
  nth_rw 2 [← himg]
  exact (Finset.sum_image (fun j₁ hj₁ j₂ hj₂ h ↦ hinj hj₁ hj₂ h)).symm

private lemma dvd_of_sum_mod_periodic {d e u : ℕ} (he : 0 < e) (hcop : d.Coprime e)
    (gd ge : ℕ → ℚ) (hgd : ∀ u', (∀ z < d, gd z = gd ((z + u') % d)) → d ∣ u')
    (hsum : ∀ y : ℕ, gd (y % d) + ge (y % e) = gd ((y + u) % d) + ge ((y + u) % e)) :
    d ∣ u := by
  refine hgd u fun z hz ↦ ?_
  have h1 := Finset.sum_congr (s₁ := Finset.range e) rfl fun j _ ↦ hsum (z + j * d)
  have hlhs : ∑ j ∈ Finset.range e, (gd ((z + j * d) % d) + ge ((z + j * d) % e)) =
      (e : ℚ) * gd z + ∑ k ∈ Finset.range e, ge k := by
    have hterm : ∀ j ∈ Finset.range e,
        gd ((z + j * d) % d) + ge ((z + j * d) % e) = gd z + ge ((z + j * d) % e) :=
      fun j _ ↦ by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_coprime_mul_shift_mod e z d he hcop ge]
  have hrhs : ∑ j ∈ Finset.range e, (gd ((z + j * d + u) % d) + ge ((z + j * d + u) % e)) =
      (e : ℚ) * gd ((z + u) % d) + ∑ k ∈ Finset.range e, ge k := by
    have hterm : ∀ j ∈ Finset.range e,
        gd ((z + j * d + u) % d) + ge ((z + j * d + u) % e) =
          gd ((z + u) % d) + ge ((z + u + j * d) % e) := fun j _ ↦ by
      rw [show z + j * d + u = z + u + j * d by ring, Nat.add_mul_mod_self_right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_coprime_mul_shift_mod e (z + u) d he hcop ge]
  rw [hlhs, hrhs] at h1
  exact mul_left_cancel₀ (by exact_mod_cast he.ne' : (e : ℚ) ≠ 0) (by linarith)

private lemma minEventualQuasiPeriod_of_decomposed_coeff {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : a.Coprime b)
    (f : ℕ → ℚ) (P : Fin (a * b * c) → Polynomial ℚ) (ga gb : ℕ → ℚ)
    (hP : ∀ n : ℕ, f n =
      (P ⟨n % (a * b * c), Nat.mod_lt n (Nat.mul_pos (Nat.mul_pos ha hb) hc)⟩).eval (n : ℚ))
    (hcoeff : ∀ r : Fin (a * b * c), (P r).coeff 0 =
      fcTerm a b c (r.val % c) + ga (r.val / c % a) + gb (r.val / c % b))
    (hga : ∀ u, (∀ z < a, ga z = ga ((z + u) % a)) → a ∣ u)
    (hgb : ∀ u, (∀ z < b, gb z = gb ((z + u) % b)) → b ∣ u) :
    minEventualQuasiPeriod ℚ f = a * b * c := by
  have hM : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hperM : EventuallyIsQuasiPolynomialOfPeriod ℚ (a * b * c) f := ⟨hM, 0, P, fun n _ ↦ hP n⟩
  set T₀ := minEventualQuasiPeriod ℚ f
  have hdvdM : T₀ ∣ a * b * c := minEventualQuasiPeriod_dvd_of_period hperM
  obtain ⟨hT₀, N, Q, hQ⟩ := minEventualQuasiPeriod_spec (R := ℚ) ⟨a * b * c, hperM⟩
  let P' : Fin (a * b * c) → Polynomial ℚ := fun r ↦ Q ⟨r.val % T₀, Nat.mod_lt _ hT₀⟩
  have heq_P : P = P' :=
    EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := 0) (N₂ := N) hM P P'
      (fun n _ ↦ hP n) (fun n hn ↦ by simpa [P', Nat.mod_mod_of_dvd n hdvdM] using hQ n hn)
  have hshift : ∀ r : Fin (a * b * c),
      (P r).coeff 0 = (P ⟨(r.val + T₀) % (a * b * c), Nat.mod_lt _ hM⟩).coeff 0 := fun r ↦ by
    have hPQ : P' r = P' ⟨(r.val + T₀) % (a * b * c), Nat.mod_lt _ hM⟩ := by
      dsimp [P']; congr 1
      exact Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hdvdM, Nat.add_mod_right])
    rw [← heq_P] at hPQ
    exact congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hPQ
  have hc_dvd : c ∣ T₀ := by
    refine dvd_of_fcTerm_periodic ha hb hc fun x hx ↦ ?_
    have hab_pos : 0 < a * b := Nat.mul_pos ha hb
    let S := ∑ y ∈ Finset.range (a * b), (ga (y % a) + gb (y % b))
    have hlhs : ∑ y : Fin (a * b), (P ⟨y.val * c + x, by nlinarith [y.isLt]⟩).coeff 0 =
        (a * b : ℚ) * fcTerm a b c x + S := by
      have hterm : ∀ y : Fin (a * b),
          (P ⟨y.val * c + x, by nlinarith [y.isLt]⟩).coeff 0 =
            fcTerm a b c x + (ga (y.val % a) + gb (y.val % b)) := fun y ↦ by
        rw [hcoeff]
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx,
          show (y.val * c + x) / c = y.val by
            rw [add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hx, zero_add]]
        ring
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun y ↦ fcTerm a b c x + (ga (y % a) + gb (y % b))),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    set x' := (x + T₀) % c
    set δ := (x + T₀) / c
    have hx' : x' < c := Nat.mod_lt _ hc
    have hδ : x + T₀ = δ * c + x' := by
      simpa [δ, x', mul_comm] using (Nat.div_add_mod (x + T₀) c).symm
    have hrhs : ∑ y : Fin (a * b),
        (P ⟨(y.val * c + x + T₀) % (a * b * c), Nat.mod_lt _ hM⟩).coeff 0 =
        (a * b : ℚ) * fcTerm a b c x' + S := by
      have hterm : ∀ y : Fin (a * b),
          (P ⟨(y.val * c + x + T₀) % (a * b * c), Nat.mod_lt _ hM⟩).coeff 0 =
            fcTerm a b c x' + (ga ((y.val + δ) % (a * b) % a) + gb ((y.val + δ) % (a * b) % b)) :=
        fun y ↦ by
          have heq_y : (y.val * c + x + T₀) % (a * b * c) = ((y.val + δ) % (a * b)) * c + x' := by
            have h1 : y.val * c + x + T₀ = (y.val + δ) * c + x' := by linarith
            have h2 : (y.val + δ) * c + x' = ((y.val + δ) / (a * b)) * (a * b * c) +
                (((y.val + δ) % (a * b)) * c + x') := by
              have hd := Nat.div_add_mod (y.val + δ) (a * b); nlinarith
            have hlt : ((y.val + δ) % (a * b)) * c + x' < a * b * c := by
              have := Nat.mod_lt (y.val + δ) hab_pos; nlinarith
            rw [h1, h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
          have hfin : (⟨(y.val * c + x + T₀) % (a * b * c), Nat.mod_lt _ hM⟩ : Fin (a * b * c)) =
              ⟨((y.val + δ) % (a * b)) * c + x', by
                have := Nat.mod_lt (y.val + δ) hab_pos; nlinarith⟩ := Fin.ext heq_y
          rw [hfin, hcoeff]
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx',
            show (((y.val + δ) % (a * b)) * c + x') / c = (y.val + δ) % (a * b) by
              rw [add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hx', zero_add]]
          ring
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
          (fun y ↦ fcTerm a b c x' + (ga ((y + δ) % (a * b) % a) + gb ((y + δ) % (a * b) % b))),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sum_range_shift_mod (a * b) δ hab_pos (fun z ↦ ga (z % a) + gb (z % b))]
      push_cast; rfl
    have hsum_eq : ∑ y : Fin (a * b), (P ⟨y.val * c + x, by nlinarith [y.isLt]⟩).coeff 0 =
        ∑ y : Fin (a * b),
          (P ⟨(y.val * c + x + T₀) % (a * b * c), Nat.mod_lt _ hM⟩).coeff 0 :=
      Finset.sum_congr rfl fun y _ ↦ hshift ⟨y.val * c + x, by nlinarith [y.isLt]⟩
    rw [hlhs, hrhs] at hsum_eq
    exact mul_left_cancel₀ (by positivity : (a * b : ℚ) ≠ 0) (by linarith)
  set u := T₀ / c
  have hu_eq : T₀ = c * u := (Nat.mul_div_cancel' hc_dvd).symm
  have hxy : ∀ y : ℕ, ga (y % a) + gb (y % b) = ga ((y + u) % a) + gb ((y + u) % b) := fun y ↦ by
    set y₀ := y % (a * b)
    have hy₀ : y₀ < a * b := Nat.mod_lt y (Nat.mul_pos ha hb)
    have h3 : (y₀ * c + T₀) % (a * b * c) = ((y₀ + u) % (a * b)) * c := by
      have hmul : y₀ * c + T₀ = (y₀ + u) * c := by rw [hu_eq]; ring
      have hdiv : (y₀ + u) * c = ((y₀ + u) / (a * b)) * (a * b * c) + ((y₀ + u) % (a * b)) * c := by
        have hd := Nat.div_add_mod (y₀ + u) (a * b); nlinarith
      have hlt : ((y₀ + u) % (a * b)) * c < a * b * c := by
        have := Nat.mod_lt (y₀ + u) (Nat.mul_pos ha hb); nlinarith
      rw [hmul, hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hs : (P ⟨y₀ * c, by nlinarith⟩).coeff 0 =
        (P ⟨((y₀ + u) % (a * b)) * c, by
          have := Nat.mod_lt (y₀ + u) (Nat.mul_pos ha hb); nlinarith⟩).coeff 0 := by
      simpa [Fin.ext_iff, h3] using hshift ⟨y₀ * c, by nlinarith⟩
    rw [hcoeff, hcoeff] at hs
    simp only [Nat.mul_mod_left, Nat.mul_div_cancel _ hc] at hs
    have hya : y₀ % a = y % a := Nat.mod_mod_of_dvd y (dvd_mul_right a b)
    have hyb : y₀ % b = y % b := Nat.mod_mod_of_dvd y (dvd_mul_left b a)
    have hyua : (y₀ + u) % (a * b) % a = (y + u) % a := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right a b), Nat.add_mod, hya, ← Nat.add_mod]
    have hyub : (y₀ + u) % (a * b) % b = (y + u) % b := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left b a), Nat.add_mod, hyb, ← Nat.add_mod]
    rw [hya, hyb, hyua, hyub] at hs; linarith
  have ha_dvd : a ∣ u := dvd_of_sum_mod_periodic hb hcop ga gb hga hxy
  have hb_dvd : b ∣ u := dvd_of_sum_mod_periodic ha hcop.symm gb ga hgb
    (fun y ↦ by rw [add_comm (gb _), add_comm (gb _)]; exact hxy y)
  have hM_dvd : a * b * c ∣ T₀ := by
    rw [hu_eq]
    simpa [mul_comm, mul_assoc] using
      Nat.mul_dvd_mul_left c (hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd)
  exact Nat.dvd_antisymm hdvdM hM_dvd

/-- **Minimal eventual quasi-period of `denumerantUpperBound`**: for positive `a, b, c` with
`a.Coprime b`, `minEventualQuasiPeriod ℚ (fun n ↦ denumerantUpperBound a b c n) = a * b * c`. -/
theorem minEventualQuasiPeriod_denumerantUpperBound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b) :
    minEventualQuasiPeriod ℚ (fun n ↦ denumerantUpperBound a b c n) = a * b * c := by
  exact minEventualQuasiPeriod_of_decomposed_coeff ha hb hc hab
    (fun n ↦ denumerantUpperBound a b c n)
    (upperConstituent a b c) (huTerm a) (huTerm b)
    (fun n ↦ (upperConstituent_eval ha hb hc n).symm)
    (upperConstituent_coeff_zero ha hb hc)
    (fun _ ↦ dvd_of_huTerm_periodic ha)
    (fun _ ↦ dvd_of_huTerm_periodic hb)

/-- **Minimal eventual quasi-period of `denumerantLowerBound`**: for positive `a, b, c` with
`a.Coprime b`, `minEventualQuasiPeriod ℚ (fun n ↦ denumerantLowerBound a b c n) = a * b * c`. -/
theorem minEventualQuasiPeriod_denumerantLowerBound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b) :
    minEventualQuasiPeriod ℚ (fun n ↦ denumerantLowerBound a b c n) = a * b * c := by
  exact minEventualQuasiPeriod_of_decomposed_coeff ha hb hc hab
    (fun n ↦ denumerantLowerBound a b c n)
    (lowerConstituent a b c) (hlTerm a) (hlTerm b)
    (fun n ↦ (lowerConstituent_eval ha hb hc n).symm)
    (lowerConstituent_coeff_zero ha hb hc)
    (fun _ ↦ dvd_of_hlTerm_periodic ha)
    (fun _ ↦ dvd_of_hlTerm_periodic hb)

/-! ### Section 3: Sharpness and Closed Form at Multiples of `a * b * c` -/

/-- **Sharpness at multiples of `abc`**: for pairwise coprime positive integers `a, b, c` and all
`k : ℕ`, `denumerantUpperBound a b c (k * (a * b * c))` equals
`(Nat.denumerant ![a, b, c] (k * (a * b * c)) : ℚ)`. -/
theorem denumerantUpperBound_mul_eq_denumerant {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) (k : ℕ) :
    denumerantUpperBound a b c (k * (a * b * c)) =
      (Nat.denumerant ![a, b, c] (k * (a * b * c) : ℕ) : ℚ) := by
  obtain ⟨β, α, hβ, hα, hβ_cop, hα_cop⟩ := popoviciu_inverses_coprime ha hab
  set n := k * (a * b * c)
  have hn_c : n / c = k * (a * b) := by
    rw [show n = (k * (a * b)) * c by simp [n]; ring, Nat.mul_div_cancel _ hc]
  have hra : n / c % a = 0 := by
    rw [hn_c, show k * (a * b) = (k * b) * a by ring, Nat.mul_mod_left]
  have hrb : n / c % b = 0 := by
    rw [hn_c, show k * (a * b) = (k * a) * b by ring, Nat.mul_mod_left]
  have hna : n / (a * c) = k * b := by
    rw [show n = (k * b) * (a * c) by simp [n]; ring, Nat.mul_div_cancel _ (Nat.mul_pos ha hc)]
  have hnb : n / (b * c) = k * a := by
    rw [show n = (k * a) * (b * c) by simp [n]; ring, Nat.mul_div_cancel _ (Nat.mul_pos hb hc)]
  have hza : (n : ℤ) - ((k * b * a + 0 : ℕ) : ℤ) * c = 0 := by simp [n]; ring
  have hzb : (n : ℤ) - ((k * a * b + 0 : ℕ) : ℤ) * c = 0 := by simp [n]; ring
  have hrem_a : ∑ t ∈ Finset.range (n / c % a + 1),
      (((β * ((n : ℤ) - ((n / (a * c) * a + t : ℕ) : ℤ) * c)) % (a : ℤ) : ℤ) : ℚ) = 0 := by
    rw [hra, zero_add, Finset.sum_range_one, hna, hza]; simp
  have hrem_b : ∑ t ∈ Finset.range (n / c % b + 1),
      (((α * ((n : ℤ) - ((n / (b * c) * b + t : ℕ) : ℤ) * c)) % (b : ℤ) : ℤ) : ℚ) = 0 := by
    rw [hrb, zero_add, Finset.sum_range_one, hnb, hzb]; simp
  rw [denumerant_fin_three_popoviciu_decomp ha hb hc hab hβ hα n,
    sum_range_emod_split n c a ha hac hβ_cop,
    sum_range_emod_split n c b hb hbc hα_cop,
    hrem_a, hrem_b, denumerantUpperBound_def, hra, hrb]
  simp

/-- **Closed-form evaluation at multiples of `abc`**: for positive `a, b, c` and all `k : ℕ`,
`denumerantUpperBound a b c (k * (a * b * c))` equals
`k ^ 2 * (a * b * c) / 2 + k * (a + b + c) / 2 + 1`. -/
theorem denumerantUpperBound_mul_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    denumerantUpperBound a b c (k * (a * b * c)) =
      (k : ℚ) ^ 2 * ((a * b * c : ℕ) : ℚ) / 2 + (k : ℚ) * ((a + b + c : ℕ) : ℚ) / 2 + 1 := by
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  set n := k * (a * b * c)
  have hnc_div : n / c = k * (a * b) := by
    rw [show n = (k * (a * b)) * c by simp [n]; ring, Nat.mul_div_cancel _ hc]
  have hnc_mod : n % c = 0 := by
    rw [show n = (k * (a * b)) * c by simp [n]; ring, Nat.mul_mod_left]
  have hra : n / c % a = 0 := by
    rw [hnc_div, show k * (a * b) = (k * b) * a by ring, Nat.mul_mod_left]
  have hrb : n / c % b = 0 := by
    rw [hnc_div, show k * (a * b) = (k * a) * b by ring, Nat.mul_mod_left]
  have hna : n / (a * c) = k * b := by
    rw [show n = (k * b) * (a * c) by simp [n]; ring, Nat.mul_div_cancel _ (Nat.mul_pos ha hc)]
  have hnb : n / (b * c) = k * a := by
    rw [show n = (k * a) * (b * c) by simp [n]; ring, Nat.mul_div_cancel _ (Nat.mul_pos hb hc)]
  rw [denumerantUpperBound_def, denumerantBoundN_def, hra, hrb, hna, hnb, hnc_div, hnc_mod]
  dsimp only [n]
  push_cast
  field_simp [ha_ne, hb_ne]
  ring

end Papers.arxiv_2610_20899

end
