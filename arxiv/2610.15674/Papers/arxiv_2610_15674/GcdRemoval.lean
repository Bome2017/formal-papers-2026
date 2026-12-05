module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Zhong Zhuang, "Coprime pairs
   with equal sum of divisors, assuming smooth shifted primes", arXiv:2610.15674,
   https://arxiv.org/abs/2610.15674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.ShiftedPrimes
public import Papers.arxiv_2610_15674.FamilyBounds

/-!
# Common-Factor Removal and Squarefree Coprime Pair Lower Bounds

This module formalizes under standard Lean axioms the greatest-common-divisor reduction and fiber
counting argument of Section 3.4 of Shisheng Li and Zhong Zhuang, *Coprime pairs with equal sum of
divisors, assuming smooth shifted primes* (`arXiv:2610.15674v1`), establishing the quantitative
lower bound on squarefree (and unrestricted) coprime pairs with equal divisor sum:
* ordered and canonically ordered GCD-reduction maps `orderedCoprimeReduction` and
  `Papers.arxiv_2610_15674.canonicalCoprimeReduction` sending `(a, b)` to `(a / g, b / g)` and
  `(min (a / g) (b / g), max (a / g) (b / g))` where `g = Nat.gcd a b`;
* squarefree common-factor cancellation: when `a` and `b` are squarefree with `σ₁(a) = σ₁(b)` and
  `a ≠ b`, the factors `g`, `u = a / g`, and `v = b / g` are squarefree and pairwise coprime,
  `σ₁(u) = σ₁(v)`, `u ≠ v`, and `canonicalCoprimeReduction (a, b)` belongs to
  `Nat.squarefreeEqualSigmaCoprimePairsReal x`;
* prime-factor intersection formulas and upper bounds `g ≤ (5y + 1)^{t - 1} ≤ x^η` for pairs
  `(a, b) ∈ Papers.arxiv_2610_15674.goodOrderedPairs P k t` sharing fewer than `t` primes;
* the `2 ⌊x^η⌋₊`-to-`1` fiber bound on `canonicalCoprimeReduction`, the counting bound
  `#(goodOrderedPairs P k t) ≤ 2 x^η h^{\mathrm{sf}}(x)`, the quantitative lower bound
  `h^{\mathrm{sf}}(x) ≥ N^2 / (4 U x^η)` (and hence `h(x) ≥ N^2 / (4 U x^η)`), its combined
  specialization to `N = P.card.choose k` and `U = #(Nat.smoothUpToReal x z)`, and concrete
  evaluation on the benchmark pair `(154, 165) ↦ (14, 15)`.

## Main declarations

- `orderedCoprimeReduction`, `canonicalCoprimeReduction`,
  `Papers.arxiv_2610_15674.sigma_one_div_gcd_eq_of_squarefree`,
  `canonicalCoprimeReduction_mem_squarefreePairsReal_of_squarefree`: GCD reduction maps
  and squarefree divisor-sum cancellation
- `Papers.arxiv_2610_15674.primeFactors_gcd_eq_inter_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.gcd_eq_prod_inter_primeFactors_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.card_primeFactors_gcd_le_of_mem_goodOrderedPairs`,
  `Papers.arxiv_2610_15674.cast_gcd_le_pow_sub_one_of_mem_goodOrderedPairs`,
  `cast_gcd_le_rpow_of_mem_goodOrderedPairs`: prime-factor intersection and `x^η` upper
  bounds on `Nat.gcd p.1 p.2` for good ordered pairs
- `Papers.arxiv_2610_15674.canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal`,
  `Papers.arxiv_2610_15674.card_filter_goodOrderedPairs_canonicalCoprimeReduction_le`,
  `card_goodOrderedPairs_le_two_mul_mul_squarefreeEqualSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.div_four_mul_rpow_le_equalSigmaCoprimeCountReal`,
  `choose_sq_div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal`: image inclusion,
  `2 ⌊x^η⌋₊`-to-`1` fiber bound, and quantitative lower bounds on `h^{\mathrm{sf}}(x)` and `h(x)`
- `Papers.arxiv_2610_15674.canonicalCoprimeReduction_benchmark`,
  `mem_squarefreeEqualSigmaCoprimePairs_canonicalCoprimeReduction_benchmark`: concrete
  benchmark verification `(154, 165) ↦ (14, 15) ∈ Nat.squarefreeEqualSigmaCoprimePairs 16`

## Source correspondence

Corresponds to `erdos824.tex` (`arXiv:2610.15674v1`), Section 3
(`\label{sec:reduction}`), Subsection 3.4 ("Removing the common factor", lines 119–125) and the
squarefree conclusion of `\label{thm:main}`:
- Squarefree GCD cancellation (`erdos824.tex`, lines 119–120):
  `orderedCoprimeReduction`, `orderedCoprimeReduction_def`,
  `fst_orderedCoprimeReduction`, `snd_orderedCoprimeReduction`,
  `orderedCoprimeReduction_swap`, `canonicalCoprimeReduction`,
  `canonicalCoprimeReduction_def`, `fst_canonicalCoprimeReduction`,
  `snd_canonicalCoprimeReduction`, `canonicalCoprimeReduction_swap`,
  `orderedCoprimeReduction_eq_or_eq_swap`, `gcd_mul_div_gcd`,
  `gcd_mul_div_gcd_right`, `gcd_mul_orderedCoprimeReduction`,
  `squarefree_gcd`, `squarefree_div_gcd`, `squarefree_div_gcd_right`,
  `coprime_div_gcd_div_gcd`, `coprime_gcd_div_gcd_left`,
  `coprime_gcd_div_gcd_right`, `sigma_one_div_gcd_eq_of_squarefree`,
  `div_gcd_ne_of_ne`, `one_le_div_gcd_left`, `one_le_div_gcd_right`,
  `Papers.arxiv_2610_15674.one_le_div_gcd_and_lt_max`,
  `Papers.arxiv_2610_15674.canonicalCoprimeReduction_mem_squarefreePairsReal_of_squarefree`
- GCD size bounds for good ordered pairs (`erdos824.tex`, lines 120–121):
  `Papers.arxiv_2610_15674.primeFactors_gcd_eq_inter_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.gcd_eq_prod_inter_primeFactors_of_mem_primeProductFamily`,
  `one_le_of_mem_goodOrderedPairs`, `one_le_gcd_of_mem_goodOrderedPairs`,
  `Papers.arxiv_2610_15674.card_primeFactors_gcd_lt_of_mem_goodOrderedPairs`,
  `Papers.arxiv_2610_15674.card_primeFactors_gcd_le_of_mem_goodOrderedPairs`,
  `Papers.arxiv_2610_15674.cast_gcd_le_pow_sub_one_of_mem_goodOrderedPairs`,
  `Papers.arxiv_2610_15674.cast_gcd_le_rpow_of_mem_goodOrderedPairs`,
  `gcd_le_floor_rpow_of_mem_goodOrderedPairs`, `sub_one_ceil_le_of_nonneg`
- Fiber counting and `h^{\mathrm{sf}}(x) ≥ N^2 / (4 U x^η)` (`erdos824.tex`, lines 121–125):
  `Papers.arxiv_2610_15674.canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal`,
  `Papers.arxiv_2610_15674.canonicalCoprimeReduction_mem_equalSigmaCoprimePairsReal`,
  `Papers.arxiv_2610_15674.card_filter_goodOrderedPairs_canonicalCoprimeReduction_le`,
  `Papers.arxiv_2610_15674.card_goodOrderedPairs_le_two_mul_floor_mul_squarefreeCountReal`,
  `card_goodOrderedPairs_le_two_mul_mul_squarefreeEqualSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.card_goodOrderedPairs_le_two_mul_mul_equalSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.div_four_mul_rpow_le_equalSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.choose_sq_div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.choose_sq_div_four_mul_rpow_le_equalSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.canonicalCoprimeReduction_benchmark`,
  `Papers.arxiv_2610_15674.mem_squarefreeEqualSigmaCoprimePairs_canonicalCoprimeReduction_benchmark`
-/

@[expose] public section

namespace Papers.arxiv_2610_15674

/-! ### Squarefree Common-Factor Removal -/

section CoprimeReduction

/-- Divides both coordinates of an ordered pair `p = (a, b)` of natural numbers by their greatest
common divisor `Nat.gcd a b`, producing `(a / Nat.gcd a b, b / Nat.gcd a b)`. -/
def orderedCoprimeReduction (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)

/-- Explicit definition of `Papers.arxiv_2610_15674.orderedCoprimeReduction`. -/
theorem orderedCoprimeReduction_def (p : ℕ × ℕ) :
    orderedCoprimeReduction p = (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2) :=
  rfl

/-- First coordinate of `Papers.arxiv_2610_15674.orderedCoprimeReduction`. -/
@[simp, grind =]
theorem fst_orderedCoprimeReduction (p : ℕ × ℕ) :
    (orderedCoprimeReduction p).1 = p.1 / Nat.gcd p.1 p.2 :=
  rfl

/-- Second coordinate of `Papers.arxiv_2610_15674.orderedCoprimeReduction`. -/
@[simp, grind =]
theorem snd_orderedCoprimeReduction (p : ℕ × ℕ) :
    (orderedCoprimeReduction p).2 = p.2 / Nat.gcd p.1 p.2 :=
  rfl

/-- Swapping the coordinates of `p` swaps the coordinates of `orderedCoprimeReduction p`. -/
theorem orderedCoprimeReduction_swap (p : ℕ × ℕ) :
    orderedCoprimeReduction p.swap = (orderedCoprimeReduction p).swap := by
  ext <;> simp [Nat.gcd_comm]

/-- Divides both coordinates of `p = (a, b)` by `Nat.gcd a b` and orders the reduced coordinates
in nondecreasing order. -/
def canonicalCoprimeReduction (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := orderedCoprimeReduction p
  if q.1 < q.2 then q else (q.2, q.1)

/-- Explicit definition of `Papers.arxiv_2610_15674.canonicalCoprimeReduction`. -/
theorem canonicalCoprimeReduction_def (p : ℕ × ℕ) :
    canonicalCoprimeReduction p =
      let q := orderedCoprimeReduction p
      if q.1 < q.2 then q else (q.2, q.1) :=
  rfl

/-- First coordinate of `Papers.arxiv_2610_15674.canonicalCoprimeReduction`. -/
@[simp, grind =]
theorem fst_canonicalCoprimeReduction (p : ℕ × ℕ) :
    (canonicalCoprimeReduction p).1 = min (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) := by
  rw [canonicalCoprimeReduction_def]
  dsimp only
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

/-- Second coordinate of `Papers.arxiv_2610_15674.canonicalCoprimeReduction`. -/
@[simp, grind =]
theorem snd_canonicalCoprimeReduction (p : ℕ × ℕ) :
    (canonicalCoprimeReduction p).2 = max (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) := by
  rw [canonicalCoprimeReduction_def]
  dsimp only
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

/-- `canonicalCoprimeReduction` is invariant under swapping the coordinates of `p`. -/
theorem canonicalCoprimeReduction_swap (p : ℕ × ℕ) :
    canonicalCoprimeReduction p.swap = canonicalCoprimeReduction p := by
  ext <;> simp [Nat.gcd_comm, min_comm, max_comm]

/-- For every pair `p`, `orderedCoprimeReduction p` equals either `canonicalCoprimeReduction p` or
its coordinate swap `(canonicalCoprimeReduction p).swap`. -/
theorem orderedCoprimeReduction_eq_or_eq_swap (p : ℕ × ℕ) :
    orderedCoprimeReduction p = canonicalCoprimeReduction p ∨
      orderedCoprimeReduction p = (canonicalCoprimeReduction p).swap := by
  rw [canonicalCoprimeReduction_def]
  dsimp only
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact recovery of the left coordinate after dividing by `Nat.gcd a b`:
`Nat.gcd a b * (a / Nat.gcd a b) = a`. -/
theorem gcd_mul_div_gcd {a b : ℕ} : Nat.gcd a b * (a / Nat.gcd a b) = a :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)

/-- Exact recovery of the right coordinate after dividing by `Nat.gcd a b`:
`Nat.gcd a b * (b / Nat.gcd a b) = b`. -/
theorem gcd_mul_div_gcd_right {a b : ℕ} : Nat.gcd a b * (b / Nat.gcd a b) = b :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)

/-- Multiplying both coordinates of `orderedCoprimeReduction p` by `Nat.gcd p.1 p.2` recovers `p`.
-/
theorem gcd_mul_orderedCoprimeReduction (p : ℕ × ℕ) :
    (Nat.gcd p.1 p.2 * (orderedCoprimeReduction p).1,
      Nat.gcd p.1 p.2 * (orderedCoprimeReduction p).2) = p := by
  ext <;> simp [gcd_mul_div_gcd, gcd_mul_div_gcd_right]

/-- If `a` is squarefree, then `Nat.gcd a b` is squarefree. -/
theorem squarefree_gcd {a b : ℕ} (ha : Squarefree a) : Squarefree (Nat.gcd a b) :=
  ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)

/-- If `a` is squarefree, then `a / Nat.gcd a b` is squarefree. -/
theorem squarefree_div_gcd {a b : ℕ} (ha : Squarefree a) : Squarefree (a / Nat.gcd a b) := by
  have hmul : Squarefree (Nat.gcd a b * (a / Nat.gcd a b)) := by rwa [gcd_mul_div_gcd]
  exact (Nat.squarefree_mul_iff.mp hmul).2.2

/-- If `b` is squarefree, then `b / Nat.gcd a b` is squarefree. -/
theorem squarefree_div_gcd_right {a b : ℕ} (hb : Squarefree b) : Squarefree (b / Nat.gcd a b) :=
  Nat.gcd_comm a b ▸ squarefree_div_gcd hb

/-- If `0 < a`, then `a / Nat.gcd a b` and `b / Nat.gcd a b` are coprime. -/
theorem coprime_div_gcd_div_gcd {a b : ℕ} (ha : 0 < a) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)

/-- If `a` is squarefree, then `Nat.gcd a b` and `a / Nat.gcd a b` are coprime. -/
theorem coprime_gcd_div_gcd_left {a b : ℕ} (ha : Squarefree a) :
    Nat.Coprime (Nat.gcd a b) (a / Nat.gcd a b) := by
  have hmul : Squarefree (Nat.gcd a b * (a / Nat.gcd a b)) := by rwa [gcd_mul_div_gcd]
  exact (Nat.squarefree_mul_iff.mp hmul).1

/-- If `b` is squarefree, then `Nat.gcd a b` and `b / Nat.gcd a b` are coprime. -/
theorem coprime_gcd_div_gcd_right {a b : ℕ} (hb : Squarefree b) :
    Nat.Coprime (Nat.gcd a b) (b / Nat.gcd a b) :=
  Nat.gcd_comm a b ▸ coprime_gcd_div_gcd_left hb

/-- For squarefree `a` and `b` with equal divisor sum `σ₁(a) = σ₁(b)`, dividing out `Nat.gcd a b`
preserves equality of divisor sums: `σ₁(a / Nat.gcd a b) = σ₁(b / Nat.gcd a b)`. -/
theorem sigma_one_div_gcd_eq_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hσ : ArithmeticFunction.sigma 1 a = ArithmeticFunction.sigma 1 b) :
    ArithmeticFunction.sigma 1 (a / Nat.gcd a b) =
      ArithmeticFunction.sigma 1 (b / Nat.gcd a b) := by
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero)
  have hσg_pos : 0 < ArithmeticFunction.sigma 1 (Nat.gcd a b) :=
    ArithmeticFunction.sigma_pos 1 (Nat.gcd a b) hg_pos.ne'
  have hσa :
      ArithmeticFunction.sigma 1 a =
        ArithmeticFunction.sigma 1 (Nat.gcd a b) *
          ArithmeticFunction.sigma 1 (a / Nat.gcd a b) := by
    conv_lhs => rw [← gcd_mul_div_gcd (a := a) (b := b)]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (coprime_gcd_div_gcd_left ha)
  have hσb :
      ArithmeticFunction.sigma 1 b =
        ArithmeticFunction.sigma 1 (Nat.gcd a b) *
          ArithmeticFunction.sigma 1 (b / Nat.gcd a b) := by
    conv_lhs => rw [← gcd_mul_div_gcd_right (a := a) (b := b)]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (coprime_gcd_div_gcd_right hb)
  rw [hσa, hσb] at hσ
  exact Nat.eq_of_mul_eq_mul_left hσg_pos hσ

/-- Distinct natural numbers `a ≠ b` have distinct reduced quotients
`a / Nat.gcd a b ≠ b / Nat.gcd a b`. -/
theorem div_gcd_ne_of_ne {a b : ℕ} (hab : a ≠ b) : a / Nat.gcd a b ≠ b / Nat.gcd a b := by
  intro heq
  apply hab
  rw [← gcd_mul_div_gcd (a := a) (b := b), heq, gcd_mul_div_gcd_right]

/-- If `0 < a`, then `1 ≤ a / Nat.gcd a b`. -/
theorem one_le_div_gcd_left {a b : ℕ} (ha : 0 < a) : 1 ≤ a / Nat.gcd a b := by
  rcases Nat.eq_zero_or_pos (a / Nat.gcd a b) with hzero | hpos
  · exfalso
    have ha_eq := gcd_mul_div_gcd (a := a) (b := b)
    rw [hzero, mul_zero] at ha_eq
    exact ha.ne ha_eq
  · exact hpos

/-- If `0 < b`, then `1 ≤ b / Nat.gcd a b`. -/
theorem one_le_div_gcd_right {a b : ℕ} (hb : 0 < b) : 1 ≤ b / Nat.gcd a b :=
  Nat.gcd_comm a b ▸ one_le_div_gcd_left hb

/-- For distinct positive integers `a ≠ b`, the canonically ordered reduced pair `q` satisfies
`1 ≤ q.1`, `q.1 < q.2`, and `q.2 ≤ max a b`. -/
theorem one_le_div_gcd_and_lt_max {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    1 ≤ (canonicalCoprimeReduction (a, b)).1 ∧
      (canonicalCoprimeReduction (a, b)).1 < (canonicalCoprimeReduction (a, b)).2 ∧
      (canonicalCoprimeReduction (a, b)).2 ≤ max a b := by
  have hu1 : 1 ≤ a / Nat.gcd a b := one_le_div_gcd_left ha
  have hv1 : 1 ≤ b / Nat.gcd a b := one_le_div_gcd_right hb
  have hne : a / Nat.gcd a b ≠ b / Nat.gcd a b := div_gcd_ne_of_ne hab
  have hule : a / Nat.gcd a b ≤ a := Nat.div_le_self a _
  have hvle : b / Nat.gcd a b ≤ b := Nat.div_le_self b _
  simp only [fst_canonicalCoprimeReduction, snd_canonicalCoprimeReduction]
  refine ⟨le_min hu1 hv1, ?_, max_le_max hule hvle⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
  · rwa [min_eq_right hgt.le, max_eq_left hgt.le]

/-- For distinct squarefree integers `a ≠ b` below `x` with `σ₁(a) = σ₁(b)`, the canonically
ordered reduced pair `canonicalCoprimeReduction (a, b)` belongs to
`Nat.squarefreeEqualSigmaCoprimePairsReal x`. -/
theorem canonicalCoprimeReduction_mem_squarefreePairsReal_of_squarefree {a b : ℕ} {x : ℝ}
    (ha : Squarefree a) (hb : Squarefree b) (hab : a ≠ b) (hax : (a : ℝ) < x) (hbx : (b : ℝ) < x)
    (hσ : ArithmeticFunction.sigma 1 a = ArithmeticFunction.sigma 1 b) :
    canonicalCoprimeReduction (a, b) ∈ Nat.squarefreeEqualSigmaCoprimePairsReal x := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  rcases one_le_div_gcd_and_lt_max ha_pos hb_pos hab with ⟨hq1, hq12, hqmax⟩
  have hqx : ((canonicalCoprimeReduction (a, b)).2 : ℝ) < x := by
    have hle : ((canonicalCoprimeReduction (a, b)).2 : ℝ) ≤ ((max a b : ℕ) : ℝ) := by
      exact_mod_cast hqmax
    exact hle.trans_lt (by rw [Nat.cast_max]; exact max_lt hax hbx)
  have hcop_uv : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := coprime_div_gcd_div_gcd ha_pos
  have hσ_uv :
      ArithmeticFunction.sigma 1 (a / Nat.gcd a b) =
        ArithmeticFunction.sigma 1 (b / Nat.gcd a b) :=
    sigma_one_div_gcd_eq_of_squarefree ha hb hσ
  have hsq_u : Squarefree (a / Nat.gcd a b) := squarefree_div_gcd ha
  have hsq_v : Squarefree (b / Nat.gcd a b) := squarefree_div_gcd_right hb
  rw [Nat.mem_squarefreeEqualSigmaCoprimePairsReal]
  refine ⟨⟨hq1, hq12, hqx, ?_⟩, ?_⟩
  · simp only [fst_canonicalCoprimeReduction, snd_canonicalCoprimeReduction]
    rcases lt_or_gt_of_ne (div_gcd_ne_of_ne hab) with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨hcop_uv, hσ_uv⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact ⟨hcop_uv.symm, hσ_uv.symm⟩
  · simp only [fst_canonicalCoprimeReduction, snd_canonicalCoprimeReduction]
    rcases lt_or_gt_of_ne (div_gcd_ne_of_ne hab) with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨hsq_u, hsq_v⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact ⟨hsq_v, hsq_u⟩

end CoprimeReduction

/-! ### GCD Upper Bounds for Good Ordered Pairs -/

section GcdBounds

/-- For `a, b ∈ primeProductFamily P k` with `P` consisting of primes, the prime factors of
`Nat.gcd a b` are precisely `a.primeFactors ∩ b.primeFactors`. -/
theorem primeFactors_gcd_eq_inter_of_mem_primeProductFamily {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k a b : ℕ} (ha : a ∈ primeProductFamily P k)
    (hb : b ∈ primeProductFamily P k) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors :=
  Nat.primeFactors_gcd (pos_of_mem_primeProductFamily hP ha).ne'
    (pos_of_mem_primeProductFamily hP hb).ne'

/-- For `a, b ∈ primeProductFamily P k` with `P` consisting of primes, `Nat.gcd a b` equals the
product of the shared prime factors `a.primeFactors ∩ b.primeFactors`. -/
theorem gcd_eq_prod_inter_primeFactors_of_mem_primeProductFamily {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k a b : ℕ} (ha : a ∈ primeProductFamily P k)
    (hb : b ∈ primeProductFamily P k) :
    Nat.gcd a b = ∏ q ∈ a.primeFactors ∩ b.primeFactors, q := by
  rw [← primeFactors_gcd_eq_inter_of_mem_primeProductFamily hP ha hb,
    Nat.prod_primeFactors_of_squarefree
      (squarefree_gcd (squarefree_of_mem_primeProductFamily hP ha))]

/-- Membership in `goodOrderedPairs P k t` forces `1 ≤ t`. -/
theorem one_le_of_mem_goodOrderedPairs {P : Finset ℕ} {k t : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ goodOrderedPairs P k t) : 1 ≤ t := by
  have hlt := (mem_goodOrderedPairs.mp hp).2
  omega

/-- For a finite set `P` of primes, every `p ∈ goodOrderedPairs P k t` satisfies
`1 ≤ Nat.gcd p.1 p.2`. -/
theorem one_le_gcd_of_mem_goodOrderedPairs {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k t : ℕ}
    {p : ℕ × ℕ} (hp : p ∈ goodOrderedPairs P k t) : 1 ≤ Nat.gcd p.1 p.2 := by
  have hp1 : p.1 ∈ primeProductFamily P k :=
    (mem_equalSigmaOrderedPairs.mp (mem_goodOrderedPairs.mp hp).1).1
  exact Nat.gcd_pos_of_pos_left p.2 (pos_of_mem_primeProductFamily hP hp1)

/-- For a finite set `P` of primes and `p ∈ goodOrderedPairs P k t`, `Nat.gcd p.1 p.2` has
strictly fewer than `t` prime factors. -/
theorem card_primeFactors_gcd_lt_of_mem_goodOrderedPairs {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k t : ℕ} {p : ℕ × ℕ} (hp : p ∈ goodOrderedPairs P k t) :
    (Nat.gcd p.1 p.2).primeFactors.card < t := by
  rcases mem_goodOrderedPairs.mp hp with ⟨hpeq, hlt⟩
  rcases mem_equalSigmaOrderedPairs.mp hpeq with ⟨hp1, hp2, _⟩
  rwa [primeFactors_gcd_eq_inter_of_mem_primeProductFamily hP hp1 hp2]

/-- For a finite set `P` of primes and `p ∈ goodOrderedPairs P k t`, `Nat.gcd p.1 p.2` has at most
`t - 1` prime factors. -/
theorem card_primeFactors_gcd_le_of_mem_goodOrderedPairs {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k t : ℕ} {p : ℕ × ℕ} (hp : p ∈ goodOrderedPairs P k t) :
    (Nat.gcd p.1 p.2).primeFactors.card ≤ t - 1 := by
  have hlt := card_primeFactors_gcd_lt_of_mem_goodOrderedPairs hP hp
  omega

/-- If `0 ≤ y` and every prime `q ∈ P` satisfies `(q : ℝ) ≤ 5 * y`, then every
`p ∈ goodOrderedPairs P k t` satisfies `(Nat.gcd p.1 p.2 : ℝ) ≤ (5 * y + 1) ^ (t - 1)`. -/
theorem cast_gcd_le_pow_sub_one_of_mem_goodOrderedPairs {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k t : ℕ} {y : ℝ} (hy : 0 ≤ y) (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) {p : ℕ × ℕ}
    (hp : p ∈ goodOrderedPairs P k t) :
    (Nat.gcd p.1 p.2 : ℝ) ≤ (5 * y + 1) ^ (t - 1) := by
  rcases mem_goodOrderedPairs.mp hp with ⟨hpeq, _⟩
  rcases mem_equalSigmaOrderedPairs.mp hpeq with ⟨hp1, hp2, _⟩
  have hsub : p.1.primeFactors ∩ p.2.primeFactors ⊆ P :=
    Finset.inter_subset_left.trans (primeFactors_subset_of_mem_primeProductFamily hP hp1)
  have hcard : (p.1.primeFactors ∩ p.2.primeFactors).card ≤ t - 1 := by
    rw [← primeFactors_gcd_eq_inter_of_mem_primeProductFamily hP hp1 hp2]
    exact card_primeFactors_gcd_le_of_mem_goodOrderedPairs hP hp
  rw [gcd_eq_prod_inter_primeFactors_of_mem_primeProductFamily hP hp1 hp2]
  push_cast
  calc
    (∏ q ∈ p.1.primeFactors ∩ p.2.primeFactors, (q : ℝ))
      ≤ ∏ _q ∈ p.1.primeFactors ∩ p.2.primeFactors, (5 * y + 1) := by
        gcongr with q hq
        exact (hPy q (hsub hq)).trans (by linarith)
    _ = (5 * y + 1) ^ (p.1.primeFactors ∩ p.2.primeFactors).card := by rw [Finset.prod_const]
    _ ≤ (5 * y + 1) ^ (t - 1) := pow_le_pow_right₀ (by linarith) hcard

/-- If `0 ≤ y`, `0 ≤ η`, `((t - 1 : ℕ) : ℝ) ≤ η * k`, `(5 * y + 1) ^ k ≤ x`, and every `q ∈ P`
satisfies `(q : ℝ) ≤ 5 * y`, then `(Nat.gcd p.1 p.2 : ℝ) ≤ x ^ η` for all
`p ∈ goodOrderedPairs P k t`. -/
theorem cast_gcd_le_rpow_of_mem_goodOrderedPairs {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k t : ℕ} {x y η : ℝ} (hy : 0 ≤ y) (hη : 0 ≤ η) (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k)
    (hkx : (5 * y + 1) ^ k ≤ x) (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) {p : ℕ × ℕ}
    (hp : p ∈ goodOrderedPairs P k t) :
    (Nat.gcd p.1 p.2 : ℝ) ≤ x ^ η := by
  have hbase : 1 ≤ 5 * y + 1 := by linarith
  calc
    (Nat.gcd p.1 p.2 : ℝ) ≤ (5 * y + 1) ^ (t - 1) :=
      cast_gcd_le_pow_sub_one_of_mem_goodOrderedPairs hP hy hPy hp
    _ = (5 * y + 1) ^ (((t - 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    _ ≤ (5 * y + 1) ^ (η * k) := Real.rpow_le_rpow_of_exponent_le hbase htη
    _ = ((5 * y + 1) ^ (k : ℝ)) ^ η := by
      rw [mul_comm η (k : ℝ), ← Real.rpow_mul (by positivity)]
    _ = ((5 * y + 1) ^ k) ^ η := by rw [Real.rpow_natCast]
    _ ≤ x ^ η := Real.rpow_le_rpow (by positivity) hkx hη

/-- Under the hypotheses of `cast_gcd_le_rpow_of_mem_goodOrderedPairs`, every
`p ∈ goodOrderedPairs P k t` satisfies `1 ≤ Nat.gcd p.1 p.2 ∧ Nat.gcd p.1 p.2 ≤ ⌊x ^ η⌋₊`. -/
theorem gcd_le_floor_rpow_of_mem_goodOrderedPairs {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k t : ℕ} {x y η : ℝ} (hy : 0 ≤ y) (hη : 0 ≤ η) (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k)
    (hkx : (5 * y + 1) ^ k ≤ x) (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) {p : ℕ × ℕ}
    (hp : p ∈ goodOrderedPairs P k t) :
    1 ≤ Nat.gcd p.1 p.2 ∧ Nat.gcd p.1 p.2 ≤ ⌊x ^ η⌋₊ := by
  have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ (5 * y + 1) ^ k) hkx
  exact ⟨one_le_gcd_of_mem_goodOrderedPairs hP hp,
    (Nat.le_floor_iff (Real.rpow_nonneg hx0 η)).mpr
      (cast_gcd_le_rpow_of_mem_goodOrderedPairs hP hy hη htη hkx hPy hp)⟩

/-- For every nonnegative real `r`, `((⌈r⌉₊ - 1 : ℕ) : ℝ) ≤ r`, discharging the exponent bound
`((t - 1 : ℕ) : ℝ) ≤ η * k` when `t = ⌈η * k⌉₊`. -/
theorem sub_one_ceil_le_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ((⌈r⌉₊ - 1 : ℕ) : ℝ) ≤ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · have hceil_pos : 1 ≤ ⌈r⌉₊ := Nat.ceil_pos.mpr hpos
    by_contra! hlt
    have := Nat.ceil_le.mpr hlt.le
    omega

end GcdBounds

/-! ### Fiber Bound and Quantitative Lower Bounds on `h^{\mathrm{sf}}(x)` and `h(x)` -/

section FiberAndLowerBound

/-- If `t ≤ k`, `(5 * y + 1) ^ k ≤ x`, and `P` consists of primes bounded above by `5 * y`, then
`canonicalCoprimeReduction` maps `goodOrderedPairs P k t` into
`Nat.squarefreeEqualSigmaCoprimePairsReal x`. -/
theorem canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y : ℝ} (htk : t ≤ k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) {p : ℕ × ℕ} (hp : p ∈ goodOrderedPairs P k t) :
    canonicalCoprimeReduction p ∈ Nat.squarefreeEqualSigmaCoprimePairsReal x := by
  have hk1 : 1 ≤ k := (one_le_of_mem_goodOrderedPairs hp).trans htk
  rcases mem_goodOrderedPairs.mp hp with ⟨hpeq, _⟩
  rcases mem_equalSigmaOrderedPairs.mp hpeq with ⟨hp1, hp2, hσ⟩
  have hp1_lt : (p.1 : ℝ) < x :=
    (cast_lt_add_one_pow_of_mem_primeProductFamily hk1 hPy hp1).trans_le hkx
  have hp2_lt : (p.2 : ℝ) < x :=
    (cast_lt_add_one_pow_of_mem_primeProductFamily hk1 hPy hp2).trans_le hkx
  simpa only [Prod.mk.eta] using
    canonicalCoprimeReduction_mem_squarefreePairsReal_of_squarefree
      (squarefree_of_mem_primeProductFamily hP hp1)
      (squarefree_of_mem_primeProductFamily hP hp2)
      (ne_of_mem_goodOrderedPairs hP htk hp) hp1_lt hp2_lt hσ

/-- Under the hypotheses of `canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal`,
`canonicalCoprimeReduction` maps `goodOrderedPairs P k t` into `Nat.equalSigmaCoprimePairsReal x`.
-/
theorem canonicalCoprimeReduction_mem_equalSigmaCoprimePairsReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y : ℝ} (htk : t ≤ k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) {p : ℕ × ℕ} (hp : p ∈ goodOrderedPairs P k t) :
    canonicalCoprimeReduction p ∈ Nat.equalSigmaCoprimePairsReal x := by
  have hmem := canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal hP htk hkx hPy hp
  rw [Nat.mem_squarefreeEqualSigmaCoprimePairsReal] at hmem
  exact Nat.mem_equalSigmaCoprimePairsReal.mpr hmem.1

private theorem card_filter_canonicalCoprimeReduction_le_of_gcd_le {F : Finset (ℕ × ℕ)} {G : ℕ}
    (hG : ∀ p ∈ F, 1 ≤ Nat.gcd p.1 p.2 ∧ Nat.gcd p.1 p.2 ≤ G) (q : ℕ × ℕ) :
    (F.filter fun p ↦ canonicalCoprimeReduction p = q).card ≤ 2 * G := by
  classical
  let leftImg : Finset (ℕ × ℕ) := (Finset.Icc 1 G).image fun g ↦ (g * q.1, g * q.2)
  let rightImg : Finset (ℕ × ℕ) := (Finset.Icc 1 G).image fun g ↦ (g * q.2, g * q.1)
  have hsub : (F.filter fun p ↦ canonicalCoprimeReduction p = q) ⊆ leftImg ∪ rightImg := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpF, hpq⟩
    have hg_mem : Nat.gcd p.1 p.2 ∈ Finset.Icc 1 G := Finset.mem_Icc.mpr (hG p hpF)
    have hrec := gcd_mul_orderedCoprimeReduction p
    rcases orderedCoprimeReduction_eq_or_eq_swap p with hord | hord
    · rw [hord, hpq] at hrec
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Nat.gcd p.1 p.2, hg_mem, hrec⟩)
    · rw [hord, hpq] at hrec
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Nat.gcd p.1 p.2, hg_mem, hrec⟩)
  have hcard_Icc : (Finset.Icc 1 G).card = G := by simp
  calc
    (F.filter fun p ↦ canonicalCoprimeReduction p = q).card
      ≤ (leftImg ∪ rightImg).card := Finset.card_le_card hsub
    _ ≤ leftImg.card + rightImg.card := Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 G).card + (Finset.Icc 1 G).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * G := by rw [hcard_Icc, two_mul]

private theorem card_le_two_mul_mul_card_of_maps_to {F Q : Finset (ℕ × ℕ)} {G : ℕ}
    (hQ : ∀ p ∈ F, canonicalCoprimeReduction p ∈ Q)
    (hG : ∀ p ∈ F, 1 ≤ Nat.gcd p.1 p.2 ∧ Nat.gcd p.1 p.2 ≤ G) :
    F.card ≤ 2 * G * Q.card := by
  rw [Finset.card_eq_sum_card_fiberwise hQ]
  calc
    (∑ q ∈ Q, (F.filter fun p ↦ canonicalCoprimeReduction p = q).card)
      ≤ ∑ _q ∈ Q, 2 * G :=
        Finset.sum_le_sum fun q _ ↦ card_filter_canonicalCoprimeReduction_le_of_gcd_le hG q
    _ = Q.card * (2 * G) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * G * Q.card := mul_comm _ _

/-- Each target pair `q` arises via `canonicalCoprimeReduction` from at most `2 * ⌊x ^ η⌋₊`
ordered pairs in `goodOrderedPairs P k t`. -/
theorem card_filter_goodOrderedPairs_canonicalCoprimeReduction_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y η : ℝ} (hy : 0 ≤ y) (hη : 0 ≤ η)
    (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) (q : ℕ × ℕ) :
    ((goodOrderedPairs P k t).filter fun p ↦ canonicalCoprimeReduction p = q).card ≤
      2 * ⌊x ^ η⌋₊ :=
  card_filter_canonicalCoprimeReduction_le_of_gcd_le
    (fun _ hp ↦ gcd_le_floor_rpow_of_mem_goodOrderedPairs hP hy hη htη hkx hPy hp) q

/-- Exact natural-number fiber bound:
`#(goodOrderedPairs P k t) ≤ 2 * ⌊x ^ η⌋₊ * h^{\mathrm{sf}}(x)` whenever `t ≤ k`, `0 ≤ y`, `0 ≤ η`,
`((t - 1 : ℕ) : ℝ) ≤ η * k`, `(5 * y + 1) ^ k ≤ x`, and every prime in `P` is at most `5 * y`. -/
theorem card_goodOrderedPairs_le_two_mul_floor_mul_squarefreeCountReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y η : ℝ} (htk : t ≤ k) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) :
    (goodOrderedPairs P k t).card ≤
      2 * ⌊x ^ η⌋₊ * Nat.squarefreeEqualSigmaCoprimeCountReal x := by
  rw [Nat.squarefreeEqualSigmaCoprimeCountReal_def]
  exact card_le_two_mul_mul_card_of_maps_to
    (fun _ hp ↦ canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal hP htk hkx hPy
      hp)
    (fun _ hp ↦ gcd_le_floor_rpow_of_mem_goodOrderedPairs hP hy hη htη hkx hPy hp)

/-- Real-valued fiber counting bound:
`((goodOrderedPairs P k t).card : ℝ) ≤ 2 * x ^ η * Nat.squarefreeEqualSigmaCoprimeCountReal x`. -/
theorem card_goodOrderedPairs_le_two_mul_mul_squarefreeEqualSigmaCoprimeCountReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y η : ℝ} (htk : t ≤ k) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) :
    ((goodOrderedPairs P k t).card : ℝ) ≤
      2 * x ^ η * (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ (5 * y + 1) ^ k) hkx
  have hfloor : (⌊x ^ η⌋₊ : ℝ) ≤ x ^ η := Nat.floor_le (Real.rpow_nonneg hx0 η)
  have hnat :=
    card_goodOrderedPairs_le_two_mul_floor_mul_squarefreeCountReal hP htk hy hη htη hkx hPy
  calc
    ((goodOrderedPairs P k t).card : ℝ)
      ≤ ((2 * ⌊x ^ η⌋₊ * Nat.squarefreeEqualSigmaCoprimeCountReal x : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = 2 * (⌊x ^ η⌋₊ : ℝ) * (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by push_cast; rfl
    _ ≤ 2 * x ^ η * (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by gcongr

/-- Real-valued fiber counting bound for `Nat.equalSigmaCoprimeCountReal`:
`((goodOrderedPairs P k t).card : ℝ) ≤ 2 * x ^ η * Nat.equalSigmaCoprimeCountReal x`. -/
theorem card_goodOrderedPairs_le_two_mul_mul_equalSigmaCoprimeCountReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y η : ℝ} (htk : t ≤ k) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) :
    ((goodOrderedPairs P k t).card : ℝ) ≤
      2 * x ^ η * (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
  have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ (5 * y + 1) ^ k) hkx
  have hle :
      (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) ≤
        (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
    exact_mod_cast Nat.squarefreeEqualSigmaCoprimeCountReal_le x
  exact (card_goodOrderedPairs_le_two_mul_mul_squarefreeEqualSigmaCoprimeCountReal
    hP htk hy hη htη hkx hPy).trans
      (mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two (Real.rpow_nonneg hx0 η)))

/-- Quantitative squarefree lower bound: if `N ^ 2 / (2 * U) ≤ (goodOrderedPairs P k t).card` with
`0 < U`, then `N ^ 2 / (4 * U * x ^ η) ≤ Nat.squarefreeEqualSigmaCoprimeCountReal x`. -/
theorem div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y η N U : ℝ} (htk : t ≤ k) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) (hU : 0 < U)
    (hgood : N ^ 2 / (2 * U) ≤ ((goodOrderedPairs P k t).card : ℝ)) :
    N ^ 2 / (4 * U * x ^ η) ≤ (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  have hx1 : 1 ≤ x :=
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 5 * y + 1)).trans hkx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hrpow_pos : 0 < x ^ η := Real.rpow_pos_of_pos hx_pos η
  have hN2 : N ^ 2 ≤ ((goodOrderedPairs P k t).card : ℝ) * (2 * U) :=
    (div_le_iff₀ (by positivity : 0 < 2 * U)).mp hgood
  have hcard :=
    card_goodOrderedPairs_le_two_mul_mul_squarefreeEqualSigmaCoprimeCountReal
      hP htk hy hη htη hkx hPy
  rw [div_le_iff₀ (by positivity : 0 < 4 * U * x ^ η)]
  calc
    N ^ 2 ≤ ((goodOrderedPairs P k t).card : ℝ) * (2 * U) := hN2
    _ ≤ (2 * x ^ η * (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ)) * (2 * U) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) * (4 * U * x ^ η) := by ring

/-- Quantitative lower bound for `Nat.equalSigmaCoprimeCountReal`: under the hypotheses of
`div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal`,
`N ^ 2 / (4 * U * x ^ η) ≤ Nat.equalSigmaCoprimeCountReal x`. -/
theorem div_four_mul_rpow_le_equalSigmaCoprimeCountReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y η N U : ℝ} (htk : t ≤ k) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y) (hU : 0 < U)
    (hgood : N ^ 2 / (2 * U) ≤ ((goodOrderedPairs P k t).card : ℝ)) :
    N ^ 2 / (4 * U * x ^ η) ≤ (Nat.equalSigmaCoprimeCountReal x : ℝ) :=
  (div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal hP htk hy hη htη hkx hPy hU
    hgood).trans (by exact_mod_cast Nat.squarefreeEqualSigmaCoprimeCountReal_le x)

/-- Combined reduction bound for `Nat.squarefreeEqualSigmaCoprimeCountReal`: if `t ≤ k`,
`2 * k ≤ P.card`, `0 ≤ y`, `0 ≤ η`, `((t - 1 : ℕ) : ℝ) ≤ η * k`, `(5 * y + 1) ^ k ≤ x`, every
prime `p ∈ P` satisfies `p ≤ 5 * y` with all prime factors of `p + 1` at most `z`, and
`2 ^ k * (2 * k / P.card) ^ t * (2 * #(Nat.smoothUpToReal x z)) ≤ 1`, then
`(P.card.choose k) ^ 2 / (4 * #(Nat.smoothUpToReal x z) * x ^ η) ≤ h^{\mathrm{sf}}(x)`. -/
theorem choose_sq_div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y z η : ℝ} (htk : t ≤ k) (hM : 2 * k ≤ P.card)
    (hy : 0 ≤ y) (hη : 0 ≤ η) (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y)
    (hPz : ∀ p ∈ P, ∀ q ∈ (p + 1).primeFactors, (q : ℝ) ≤ z)
    (hsmall :
      (2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t *
          (2 * ((Nat.smoothUpToReal x z).card : ℝ)) ≤ 1) :
    (P.card.choose k : ℝ) ^ 2 / (4 * ((Nat.smoothUpToReal x z).card : ℝ) * x ^ η) ≤
      (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  have hx1 : 1 ≤ x :=
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 5 * y + 1)).trans hkx
  have h1_mem : 1 ∈ Nat.smoothUpToReal x z :=
    Nat.mem_smoothUpToReal_iff_prime_dvd.mpr
      ⟨le_rfl, by exact_mod_cast hx1, fun q hq hqd ↦ (hq.not_dvd_one hqd).elim⟩
  have hS_ne : (Nat.smoothUpToReal x z).Nonempty := ⟨1, h1_mem⟩
  have hU_pos : (0 : ℝ) < (Nat.smoothUpToReal x z).card := by
    exact_mod_cast Finset.card_pos.mpr hS_ne
  have hcs :
      (P.card.choose k : ℝ) ^ 2 / ((Nat.smoothUpToReal x z).card : ℝ) ≤
        ((equalSigmaOrderedPairs (primeProductFamily P k)).card : ℝ) := by
    simpa only [card_primeProductFamily_of_primes hP k] using
      div_le_card_equalSigmaOrderedPairs hS_ne
        (fun a ha ↦ sigma_one_mem_smoothUpToReal_of_mem_primeProductFamily hP hkx hPy hPz ha)
  have hbad :
      ((manySharedPrimePairs P k t).card : ℝ) ≤
        (P.card.choose k : ℝ) ^ 2 / (2 * ((Nat.smoothUpToReal x z).card : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      ((manySharedPrimePairs P k t).card : ℝ) * (2 * ((Nat.smoothUpToReal x z).card : ℝ))
        ≤ ((P.card.choose k : ℝ) ^ 2 * (2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t) *
            (2 * ((Nat.smoothUpToReal x z).card : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_manySharedPrimePairs_le_sq_mul hP htk hM) (by positivity)
      _ = (P.card.choose k : ℝ) ^ 2 *
            ((2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t *
              (2 * ((Nat.smoothUpToReal x z).card : ℝ))) := by ring
      _ ≤ (P.card.choose k : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ = (P.card.choose k : ℝ) ^ 2 := mul_one _
  have hgood :
      (P.card.choose k : ℝ) ^ 2 / (2 * ((Nat.smoothUpToReal x z).card : ℝ)) ≤
        ((goodOrderedPairs P k t).card : ℝ) := by
    have hsub := card_equalSigmaOrderedPairs_sub_le_card_goodOrderedPairs P k t
    have hhalf :
        (P.card.choose k : ℝ) ^ 2 / ((Nat.smoothUpToReal x z).card : ℝ) -
          (P.card.choose k : ℝ) ^ 2 / (2 * ((Nat.smoothUpToReal x z).card : ℝ)) =
        (P.card.choose k : ℝ) ^ 2 / (2 * ((Nat.smoothUpToReal x z).card : ℝ)) := by
      field_simp [hU_pos.ne']
      ring
    linarith
  exact div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal hP htk hy hη htη hkx hPy hU_pos
    hgood

/-- Combined reduction bound for `Nat.equalSigmaCoprimeCountReal` under the hypotheses of
`choose_sq_div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal`. -/
theorem choose_sq_div_four_mul_rpow_le_equalSigmaCoprimeCountReal {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} {x y z η : ℝ} (htk : t ≤ k) (hM : 2 * k ≤ P.card)
    (hy : 0 ≤ y) (hη : 0 ≤ η) (htη : ((t - 1 : ℕ) : ℝ) ≤ η * k) (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * y)
    (hPz : ∀ p ∈ P, ∀ q ∈ (p + 1).primeFactors, (q : ℝ) ≤ z)
    (hsmall :
      (2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t *
          (2 * ((Nat.smoothUpToReal x z).card : ℝ)) ≤ 1) :
    (P.card.choose k : ℝ) ^ 2 / (4 * ((Nat.smoothUpToReal x z).card : ℝ) * x ^ η) ≤
      (Nat.equalSigmaCoprimeCountReal x : ℝ) :=
  (choose_sq_div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal
    hP htk hM hy hη htη hkx hPy hPz hsmall).trans
    (by exact_mod_cast Nat.squarefreeEqualSigmaCoprimeCountReal_le x)

/-! ### Concrete Intended-Domain Benchmark Verification -/

/-- On the benchmark good ordered pair `(154, 165) = (11 * 14, 11 * 15)` (and its swap
`(165, 154)`), `canonicalCoprimeReduction` removes the shared prime factor `11` to yield
`(14, 15)`. -/
theorem canonicalCoprimeReduction_benchmark :
    canonicalCoprimeReduction (154, 165) = (14, 15) ∧
      canonicalCoprimeReduction (165, 154) = (14, 15) := by
  decide

/-- The reduced pair `canonicalCoprimeReduction (154, 165) = (14, 15)` belongs to
`Nat.squarefreeEqualSigmaCoprimePairs 16` (`σ₁(14) = σ₁(15) = 24`) and instantiates
`canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal` on the intended-domain
benchmark witness `mem_goodOrderedPairs_benchmark`. -/
theorem mem_squarefreeEqualSigmaCoprimePairs_canonicalCoprimeReduction_benchmark :
    canonicalCoprimeReduction (154, 165) ∈ Nat.squarefreeEqualSigmaCoprimePairs 16 ∧
      canonicalCoprimeReduction (154, 165) ∈
        Nat.squarefreeEqualSigmaCoprimePairsReal ((5 * (11 / 5 : ℝ) + 1) ^ 3) := by
  refine ⟨?_, ?_⟩
  · rw [canonicalCoprimeReduction_benchmark.1]
    exact Nat.mem_squarefreeEqualSigmaCoprimePairs_fourteen_fifteen le_rfl
  · refine canonicalCoprimeReduction_mem_squarefreeEqualSigmaCoprimePairsReal
      (by decide : ∀ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p.Prime)
      (by decide : 2 ≤ 3) le_rfl (fun q hq ↦ ?_) mem_goodOrderedPairs_benchmark
    have hq_le : q ≤ 11 := by
      fin_cases hq <;> decide
    have hq_real : (q : ℝ) ≤ 11 := by exact_mod_cast hq_le
    linarith

end FiberAndLowerBound

end Papers.arxiv_2610_15674
