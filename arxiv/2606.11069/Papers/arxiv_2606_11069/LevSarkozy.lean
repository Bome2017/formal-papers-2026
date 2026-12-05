module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu,
   Xiamiao Zhao, "Adjacent comparison bounds and extremal sets for Ruzsa numbers",
   arXiv:2606.11069, https://arxiv.org/abs/2606.11069. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.RuzsaNumber

import PaperLib.Combinatorics.Additive.Bohr
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The Lev–Sárközy Inequality, Chen's Lower Bound, and the Sándor–Yang Bound for Ruzsa Numbers

This module formalizes, under standard Lean axioms, the additive-energy and discrete-Fourier
mean-square lower bounds for self-convolutions on finite abelian groups together with their
applications to lower bounds and algebraic obstructions for modular Ruzsa numbers `R_m`.

1. **Additive energy, difference convolutions, and quotient-remainder lower bounds**:
   - The second moment of self-convolution `∑ g, r_A(g)^2` equals `Finset.addEnergy A A` and
     coincides with the difference-convolution second moment `∑ t, r_{A, -A}(t)^2`.
   - Separating `r_{A, -A}(0) = #A` and applying discrete convexity `(d - q)(d - q - 1) ≥ 0` on
     `G \ {0}` yields both the linear tangent lower bound `sum_sq_addConvolution_ge_linear` for
     arbitrary integer slopes `q : ℤ` and the sharp Euclidean quotient-remainder bound
     `sum_sq_addConvolution_ge_quot_rem`.
2. **Mean-shift identity and the Lev–Sárközy inequality**:
   - Variance decomposition `sum_addConvolution_sub_sq_eq` shifting an arbitrary center `c : ℝ` to
     the mean `#A ^ 2 / Fintype.card G`.
   - Cauchy–Schwarz over the `Fintype.card G - 1` nontrivial additive characters (via Parseval and
     fourth-moment Fourier energy from `PaperLib.Combinatorics.Additive.Bohr`) yields the
     mean-shifted Lev–Sárközy bound `lev_sarkozy_mean_shift` and the classical Lev–Sárközy
     inequality in both `Finset` form (`lev_sarkozy_finset`) and decidability-free `Set` form
     (`lev_sarkozy`).
3. **Chen's lower bound (`3 ≤ R_m` for `m ≥ 4`)**:
   - Evaluating `lev_sarkozy_mean_shift` at `c = 3 / 2` and factoring the resulting quartic defect
     establishes `three_le_ruzsaNumber`.
4. **Parity bounds, multiplicity profiles, and the Sándor–Yang bound (`6 ≤ R_m` for `m > 45`)**:
   - Off-diagonal `Prod.swap` pairing shows `#{g | Odd (r_A g)} ≤ #A`, with equality on `ZMod m`
     when `m` is odd (`card_filter_odd_addConvolution_eq_card_of_odd`).
   - Reusable cardinality, parity-centered mean-square, linear-envelope, and multiplicity-profile
     obstructions for `r`-bounded additive bases
     (`two_mul_card_le_card_mul_succ_of_isBoundedAddBasis`,
     `card_sq_le_mul_card_of_isBoundedAddBasis`, `sum_addConvolution_sub_succ_half_sq_le`,
     `sum_sq_addConvolution_le_linear_of_isBoundedAddBasis`,
     `exists_multiplicity_profile_of_isBoundedAddBasis`).
   - Proof that no `5`-bounded additive basis exists in `ZMod m` for `m > 45`
     (`not_exists_isBoundedAddBasis_five_of_gt_45`), yielding `six_le_ruzsaNumber_of_gt_45`,
     together with the eventual stability conjecture `RuzsaSixFromFortyConjecture`.

## Main declarations

* `Papers.arxiv_2606_11069.sum_sq_addConvolution_eq_addEnergy`
* `Papers.arxiv_2606_11069.sum_sq_addConvolution_eq_sum_sq_sub`
* `Papers.arxiv_2606_11069.sum_sq_addConvolution_ge_linear`
* `Papers.arxiv_2606_11069.sum_sq_addConvolution_ge_quot_rem`
* `Papers.arxiv_2606_11069.sum_addConvolution_sub_sq_eq`
* `Papers.arxiv_2606_11069.lev_sarkozy_mean_shift`
* `Papers.arxiv_2606_11069.lev_sarkozy_finset`
* `Papers.arxiv_2606_11069.lev_sarkozy`
* `Papers.arxiv_2606_11069.three_le_ruzsaNumber`
* `Papers.arxiv_2606_11069.card_filter_odd_addConvolution_le_card`
* `Papers.arxiv_2606_11069.card_filter_odd_addConvolution_eq_card_of_odd`
* `Papers.arxiv_2606_11069.sum_addConvolution_sub_succ_half_sq_le`
* `Papers.arxiv_2606_11069.sum_sq_addConvolution_le_linear_of_isBoundedAddBasis`
* `Papers.arxiv_2606_11069.exists_multiplicity_profile_of_isBoundedAddBasis`
* `Papers.arxiv_2606_11069.not_exists_isBoundedAddBasis_five_of_gt_45`
* `Papers.arxiv_2606_11069.six_le_ruzsaNumber_of_gt_45`
* `Papers.arxiv_2606_11069.RuzsaSixFromFortyConjecture`

## Source correspondence

From `Version-2-revisited.tex` (`arXiv:2606.11069`):
* Section 1, line 181 (Chen's lower bound $R_m \ge 3$ for $m \ne 1, 2, 3$):
  `three_le_ruzsaNumber`.
* Section 1, eq. `\label{eq-sec-1-1}` and lines 221–224, and Section 2.1, eq. `\label{eq:k-range}`:
  `two_mul_card_le_card_mul_succ_of_isBoundedAddBasis`, `eight_mul_card_lt_sq_of_isBoundedAddBasis`,
  `card_sq_le_mul_card_of_isBoundedAddBasis`.
* Section 2.1, Proposition 2.1:
  `not_exists_isBoundedAddBasis_five_of_gt_45`, `six_le_ruzsaNumber_of_gt_45`.
* Section 2.1, Lemma 2.1 (`\label{lem-L-S}`, Lev–Sárközy inequality):
  `lev_sarkozy_finset`, `lev_sarkozy`.
* Section 2.1, eqs. `\label{eq:upper-c3}`, `\label{eq:dist1}`–`\label{eq:dist3}`, lines 370–398:
  `sum_sq_addConvolution_eq_addEnergy`, `sum_sq_addConvolution_eq_sum_sq_sub`,
  `sum_sq_addConvolution_ge_linear`, `sum_sq_addConvolution_ge_quot_rem`,
  `sum_addConvolution_sub_mean_sq_ge_quot_rem`, `card_filter_odd_addConvolution_le_card`,
  `card_filter_odd_addConvolution_eq_card_of_odd`,
  `exists_multiplicity_profile_of_isBoundedAddBasis`.
* Section 2.2, Conjecture 2.1:
  `RuzsaSixFromFortyConjecture`, `ruzsaSixFromFortyConjecture_def`,
  `ruzsaSixFromFortyConjecture_iff`.
* Section 4, eqs. `\label{eq-3-1}`, and `\label{eq-3-3}` (lines 890–910):
  `sum_addConvolution_sub_sq_eq`, `lev_sarkozy_mean_shift`,
  `sum_addConvolution_sub_succ_half_sq_le`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Pointwise Combinatorics.Additive

namespace Papers.arxiv_2606_11069

/-! ### 1. Additive Energy, Difference Convolutions, and Quotient-Remainder Lower Bounds -/

section ConvolutionEnergy

private lemma addConvolution_neg_self_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : A.addConvolution (-A) 0 = #A := by
  rw [← Finset.card_inter_vadd, zero_vadd, Finset.inter_self]

private lemma addEnergy_neg_right {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    Finset.addEnergy A (-B) = Finset.addEnergy A B := by
  rw [Finset.addEnergy, Finset.addEnergy]
  refine Finset.card_nbij' (fun x ↦ ((x.1.1, x.1.2), (-x.2.2, -x.2.1)))
    (fun y ↦ ((y.1.1, y.1.2), (-y.2.2, -y.2.1))) ?_ ?_
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
  · rintro ⟨⟨a₁, a₂⟩, ⟨c₁, c₂⟩⟩ hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hx ⊢
    rcases hx with ⟨⟨⟨ha₁, ha₂⟩, ⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, rfl⟩⟩, heq⟩
    refine ⟨⟨⟨ha₁, ha₂⟩, by simpa using hb₂, by simpa using hb₁⟩, ?_⟩
    have h' : a₁ - b₁ = a₂ - b₂ := by simpa [sub_eq_add_neg] using heq
    simpa [sub_eq_add_neg] using sub_eq_sub_iff_add_eq_add.mp h'
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hy ⊢
    exact ⟨⟨hy.1.1, ⟨b₂, hy.1.2.2, rfl⟩, ⟨b₁, hy.1.2.1, rfl⟩⟩,
      by simpa [sub_eq_add_neg] using sub_eq_sub_iff_add_eq_add.mpr hy.2⟩

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma sum_addConvolution [DecidableEq G] (A B : Finset G) :
    ∑ g : G, A.addConvolution B g = #A * #B := by
  simp_rw [← Set.addRepCount_coe]
  simpa [Set.ncard_coe_finset] using Set.sum_addRepCount (A : Set G) (B : Set G)

private lemma sum_addConvolution_self [DecidableEq G] (A : Finset G) :
    ∑ g : G, A.addConvolution A g = #A ^ 2 := by
  rw [sum_addConvolution, sq]

private lemma sum_erase_zero_addConvolution_neg_self [DecidableEq G] (A : Finset G) :
    ∑ t ∈ (Finset.univ : Finset G).erase 0, A.addConvolution (-A) t = #A ^ 2 - #A := by
  have htot : ∑ t : G, A.addConvolution (-A) t = #A ^ 2 := by
    rw [sum_addConvolution, Finset.card_neg, sq]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G)), addConvolution_neg_self_zero] at htot
  omega

/-- The sum of squares of the self-convolution `A.addConvolution A` over a finite abelian group
`G` equals the additive energy `Finset.addEnergy A A`. -/
theorem sum_sq_addConvolution_eq_addEnergy [DecidableEq G] (A : Finset G) :
    ∑ g : G, (A.addConvolution A g) ^ 2 = Finset.addEnergy A A := by
  rw [Finset.addEnergy_eq_sum_sq]; simp_rw [Finset.card_add_eq]

/-- **Difference-convolution energy identity**: the sum of squares of `A.addConvolution A` equals
the sum of squares of the difference convolution `A.addConvolution (-A)`. -/
theorem sum_sq_addConvolution_eq_sum_sq_sub [DecidableEq G] (A : Finset G) :
    ∑ g : G, (A.addConvolution A g) ^ 2 = ∑ t : G, (A.addConvolution (-A) t) ^ 2 := by
  rw [sum_sq_addConvolution_eq_addEnergy, ← addEnergy_neg_right A A, Finset.addEnergy_eq_sum_sq]
  simp_rw [Finset.card_add_eq]

private lemma int_linear_le_sq (d q : ℤ) : (2 * q + 1) * d - q * (q + 1) ≤ d ^ 2 := by
  have hprod : 0 ≤ (d - q) * (d - q - 1) := by
    rcases le_or_gt (d - q) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith [show (d - q) * (d - q - 1) = d ^ 2 - ((2 * q + 1) * d - q * (q + 1)) by ring]

/-- **Discrete tangent-line lower bound on additive energy**: for any finite subset `A` of a finite
abelian group `G` and any integer slope parameter `q : ℤ`,
`#A ^ 2 + (2 * q + 1) * (#A ^ 2 - #A) - q * (q + 1) * (|G| - 1) ≤ ∑ g, r_A(g) ^ 2`. -/
theorem sum_sq_addConvolution_ge_linear [DecidableEq G] (A : Finset G) (q : ℤ) :
    (#A : ℤ) ^ 2 + (2 * q + 1) * ((#A : ℤ) ^ 2 - #A) -
        q * (q + 1) * ((Fintype.card G : ℤ) - 1) ≤
      ∑ g : G, (A.addConvolution A g : ℤ) ^ 2 := by
  let S : Finset G := Finset.univ.erase 0
  have hS_card : (#S : ℤ) = (Fintype.card G : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsum_S : ∑ t ∈ S, (A.addConvolution (-A) t : ℤ) = (#A : ℤ) ^ 2 - #A := by
    have hz : ((∑ t ∈ S, A.addConvolution (-A) t : ℕ) : ℤ) = ((#A ^ 2 - #A : ℕ) : ℤ) :=
      congrArg Nat.cast (sum_erase_zero_addConvolution_neg_self A)
    rwa [Nat.cast_sum, Nat.cast_sub (Nat.le_self_pow two_ne_zero #A), Nat.cast_pow] at hz
  have hlin : (2 * q + 1) * ((#A : ℤ) ^ 2 - #A) - q * (q + 1) * ((Fintype.card G : ℤ) - 1) ≤
      ∑ t ∈ S, (A.addConvolution (-A) t : ℤ) ^ 2 := by
    calc
      (2 * q + 1) * ((#A : ℤ) ^ 2 - #A) - q * (q + 1) * ((Fintype.card G : ℤ) - 1)
        = ∑ t ∈ S, ((2 * q + 1) * (A.addConvolution (-A) t : ℤ) - q * (q + 1)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
              hsum_S, hS_card]; ring
      _ ≤ ∑ t ∈ S, (A.addConvolution (-A) t : ℤ) ^ 2 :=
            Finset.sum_le_sum fun _ _ ↦ int_linear_le_sq _ q
  have htot : ∑ g : G, (A.addConvolution A g : ℤ) ^ 2 =
      (∑ t ∈ S, (A.addConvolution (-A) t : ℤ) ^ 2) + (#A : ℤ) ^ 2 := by
    have hsub_eq : ∑ g : G, (A.addConvolution A g : ℤ) ^ 2 =
        ∑ t : G, (A.addConvolution (-A) t : ℤ) ^ 2 := by
      exact_mod_cast sum_sq_addConvolution_eq_sum_sq_sub A
    rw [hsub_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G)), addConvolution_neg_self_zero]
  linarith

/-- **Quotient-remainder lower bound on additive energy**: writing `#A ^ 2 - #A = q * (|G| - 1) + r`
via Euclidean division in a nontrivial finite abelian group `G`, the self-convolution second moment
is bounded below by `#A ^ 2 + q ^ 2 * (|G| - 1) + (2 * q + 1) * r`. -/
theorem sum_sq_addConvolution_ge_quot_rem [Nontrivial G] [DecidableEq G] (A : Finset G) :
    #A ^ 2 + ((#A ^ 2 - #A) / (Fintype.card G - 1)) ^ 2 * (Fintype.card G - 1) +
        (2 * ((#A ^ 2 - #A) / (Fintype.card G - 1)) + 1) *
          ((#A ^ 2 - #A) % (Fintype.card G - 1)) ≤
      ∑ g : G, (A.addConvolution A g) ^ 2 := by
  let M : ℕ := #A ^ 2 - #A
  let D : ℕ := Fintype.card G - 1
  let q : ℕ := M / D
  let r : ℕ := M % D
  have hdiv : (D : ℤ) * (q : ℤ) + (r : ℤ) = (M : ℤ) := by exact_mod_cast Nat.div_add_mod M D
  have hM : (M : ℤ) = (#A : ℤ) ^ 2 - #A := by
    dsimp [M]; rw [Nat.cast_sub (Nat.le_self_pow two_ne_zero #A), Nat.cast_pow]
  have hD : (D : ℤ) = (Fintype.card G : ℤ) - 1 := by
    dsimp [D]; rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hlin := sum_sq_addConvolution_ge_linear A (q : ℤ)
  have hident : (#A : ℤ) ^ 2 + (2 * (q : ℤ) + 1) * ((#A : ℤ) ^ 2 - #A) -
        (q : ℤ) * ((q : ℤ) + 1) * ((Fintype.card G : ℤ) - 1) =
      (#A : ℤ) ^ 2 + (q : ℤ) ^ 2 * (D : ℤ) + (2 * (q : ℤ) + 1) * (r : ℤ) := by
    rw [← hM, ← hD, ← hdiv]; ring
  rw [hident] at hlin
  exact_mod_cast hlin

end ConvolutionEnergy

/-! ### 2. Mean-Shift Identity and the Lev–Sárközy Inequality -/

section LevSarkozy

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Mean-shift variance decomposition**: for any finite subset `A` of a finite abelian group `G`
and any real shift `c`, the centered second moment around `c` decomposes into the variance around
the mean `#A ^ 2 / Fintype.card G` plus `Fintype.card G * (#A ^ 2 / Fintype.card G - c) ^ 2`. -/
theorem sum_addConvolution_sub_sq_eq [DecidableEq G] (A : Finset G) (c : ℝ) :
    ∑ g : G, ((A.addConvolution A g : ℝ) - c) ^ 2 =
      ∑ g : G, ((A.addConvolution A g : ℝ) - (#A : ℝ) ^ 2 / Fintype.card G) ^ 2 +
        Fintype.card G * ((#A : ℝ) ^ 2 / Fintype.card G - c) ^ 2 := by
  let N : ℝ := Fintype.card G
  let α : ℝ := (#A : ℝ) ^ 2 / N
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hsum_r : ∑ g : G, (A.addConvolution A g : ℝ) = (#A : ℝ) ^ 2 := by
    exact_mod_cast sum_addConvolution_self A
  have hsum_dev : ∑ g : G, ((A.addConvolution A g : ℝ) - α) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (#A : ℝ) ^ 2 - N * ((#A : ℝ) ^ 2 / N) = 0
    rw [mul_div_cancel₀ _ hN_ne, sub_self]
  have hpt : ∀ g : G, ((A.addConvolution A g : ℝ) - c) ^ 2 =
      ((A.addConvolution A g : ℝ) - α) ^ 2 +
        2 * (α - c) * ((A.addConvolution A g : ℝ) - α) + (α - c) ^ 2 := fun _ ↦ by ring
  calc
    ∑ g : G, ((A.addConvolution A g : ℝ) - c) ^ 2
      = ∑ g : G, (((A.addConvolution A g : ℝ) - α) ^ 2 +
          2 * (α - c) * ((A.addConvolution A g : ℝ) - α) + (α - c) ^ 2) :=
        Finset.sum_congr rfl fun g _ ↦ hpt g
    _ = (∑ g : G, ((A.addConvolution A g : ℝ) - α) ^ 2) +
          2 * (α - c) * (∑ g : G, ((A.addConvolution A g : ℝ) - α)) +
          ∑ _g : G, (α - c) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ g : G, ((A.addConvolution A g : ℝ) - α) ^ 2 + N * (α - c) ^ 2 := by
        rw [hsum_dev, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Expanding the variance of `A.addConvolution A` around its mean expresses it as
`(∑ g, r_A(g) ^ 2) - #A ^ 4 / |G|`. -/
theorem sum_addConvolution_sub_mean_sq_eq [DecidableEq G] (A : Finset G) :
    ∑ g : G, ((A.addConvolution A g : ℝ) - (#A : ℝ) ^ 2 / Fintype.card G) ^ 2 =
      (∑ g : G, (A.addConvolution A g : ℝ) ^ 2) - (#A : ℝ) ^ 4 / Fintype.card G := by
  have h0 := sum_addConvolution_sub_sq_eq A 0
  have hN_ne : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [sub_zero] at h0
  have hmul : (Fintype.card G : ℝ) * ((#A : ℝ) ^ 2 / Fintype.card G) ^ 2 =
      (#A : ℝ) ^ 4 / Fintype.card G := by
    field_simp
  linarith

/-- **Quotient-remainder lower bound on convolution variance**: combining
`sum_sq_addConvolution_ge_quot_rem` with `sum_addConvolution_sub_mean_sq_eq` bounds the centered
second moment around `#A ^ 2 / |G|` from below by
`#A ^ 2 + q ^ 2 * (|G| - 1) + (2 * q + 1) * r - #A ^ 4 / |G|`. -/
theorem sum_addConvolution_sub_mean_sq_ge_quot_rem [Nontrivial G] [DecidableEq G] (A : Finset G) :
    (#A : ℝ) ^ 2 +
        (((#A ^ 2 - #A) / (Fintype.card G - 1) : ℕ) : ℝ) ^ 2 * ((Fintype.card G : ℝ) - 1) +
        (2 * (((#A ^ 2 - #A) / (Fintype.card G - 1) : ℕ) : ℝ) + 1) *
          (((#A ^ 2 - #A) % (Fintype.card G - 1) : ℕ) : ℝ) -
        (#A : ℝ) ^ 4 / Fintype.card G ≤
      ∑ g : G, ((A.addConvolution A g : ℝ) - (#A : ℝ) ^ 2 / Fintype.card G) ^ 2 := by
  have hqr : ((#A ^ 2 + ((#A ^ 2 - #A) / (Fintype.card G - 1)) ^ 2 * (Fintype.card G - 1) +
      (2 * ((#A ^ 2 - #A) / (Fintype.card G - 1)) + 1) *
        ((#A ^ 2 - #A) % (Fintype.card G - 1)) : ℕ) : ℝ) ≤
      ∑ g : G, (A.addConvolution A g : ℝ) ^ 2 := by
    exact_mod_cast sum_sq_addConvolution_ge_quot_rem A
  have hsub : ((Fintype.card G - 1 : ℕ) : ℝ) = (Fintype.card G : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  push_cast [hsub] at hqr
  rw [sum_addConvolution_sub_mean_sq_eq]
  linarith

private lemma fourier_moment_ineq [DecidableEq G] (A : Finset G) :
    ((Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2) ^ 2 ≤
      ((Fintype.card G : ℝ) - 1) *
        ((Fintype.card G : ℝ) * (Finset.addEnergy A A : ℝ) - (#A : ℝ) ^ 4) := by
  classical
  let S : Finset (AddChar G ℂ) := Finset.univ.erase 0
  have hS_card : (#S : ℝ) = (Fintype.card G : ℝ) - 1 := by
    have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
    have hcard_S : #S = Fintype.card G - 1 := by
      simp [S, Finset.card_erase_of_mem, AddChar.card_eq]
    rw [hcard_S, Nat.cast_sub h1, Nat.cast_one]
  have h2 : ∑ ψ ∈ S, ‖ψ.charSum A‖ ^ 2 = (Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2 := by
    have htot := AddChar.sum_norm_charSum_sq A
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ)), AddChar.zero_charSum,
      Complex.norm_natCast] at htot
    linarith
  have h4 : ∑ ψ ∈ S, (‖ψ.charSum A‖ ^ 2) ^ 2 =
      (Fintype.card G : ℝ) * (Finset.addEnergy A A : ℝ) - (#A : ℝ) ^ 4 := by
    have htot := AddChar.sum_norm_charSum_pow_four A
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ)), AddChar.zero_charSum,
      Complex.norm_natCast] at htot
    have hpow : ∑ ψ ∈ S, (‖ψ.charSum A‖ ^ 2) ^ 2 = ∑ ψ ∈ S, ‖ψ.charSum A‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpow]
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun ψ : AddChar G ℂ ↦ ‖ψ.charSum A‖ ^ 2)
  rw [h2, hS_card, h4] at hcs
  exact hcs

/-- **Mean-shifted Lev–Sárközy inequality**: for any finite subset `A` of a nontrivial finite
abelian group `G` and any real shift `c`,
`#A ^ 2 * (|G| - #A) ^ 2 / (|G| * (|G| - 1)) + |G| * (#A ^ 2 / |G| - c) ^ 2`
is bounded above by `∑ g, (r_A(g) - c) ^ 2`. -/
theorem lev_sarkozy_mean_shift [Nontrivial G] [DecidableEq G] (A : Finset G) (c : ℝ) :
    (#A : ℝ) ^ 2 * (Fintype.card G - #A) ^ 2 / (Fintype.card G * (Fintype.card G - 1)) +
        Fintype.card G * ((#A : ℝ) ^ 2 / Fintype.card G - c) ^ 2 ≤
      ∑ g : G, ((A.addConvolution A g : ℝ) - c) ^ 2 := by
  rw [sum_addConvolution_sub_sq_eq A c]
  gcongr
  rw [sum_addConvolution_sub_mean_sq_eq]
  have h1lt : 1 < Fintype.card G := Fintype.one_lt_card
  have hN_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast (show 0 < Fintype.card G by omega)
  have hN1_pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast h1lt
    linarith
  have hprod_pos : (0 : ℝ) < (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) :=
    mul_pos hN_pos hN1_pos
  have hE : ∑ g : G, (A.addConvolution A g : ℝ) ^ 2 = (Finset.addEnergy A A : ℝ) := by
    exact_mod_cast sum_sq_addConvolution_eq_addEnergy A
  rw [hE, div_le_iff₀ hprod_pos]
  have hcs := fourier_moment_ineq A
  have hlhs : (#A : ℝ) ^ 2 * ((Fintype.card G : ℝ) - #A) ^ 2 =
      ((Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2) ^ 2 := by ring
  have hrhs : ((Finset.addEnergy A A : ℝ) - (#A : ℝ) ^ 4 / Fintype.card G) *
      ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) =
      ((Fintype.card G : ℝ) - 1) *
        ((Fintype.card G : ℝ) * (Finset.addEnergy A A : ℝ) - (#A : ℝ) ^ 4) := by
    have hN_ne : (Fintype.card G : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  rw [hlhs, hrhs]
  exact hcs

/-- **Lev–Sárközy inequality (`Finset` version)**: for any finite subset `A` of a nontrivial finite
abelian group `G` and any real number `c`,
`1 / (|G| - 1) * (#A ^ 4 / |G| - 2 * #A ^ 3 + #A ^ 2 * |G|) ≤ ∑ g : G, (r_A(g) - c) ^ 2`. -/
theorem lev_sarkozy_finset [Nontrivial G] [DecidableEq G] (A : Finset G) (c : ℝ) :
    1 / ((Fintype.card G : ℝ) - 1) *
        ((#A : ℝ) ^ 4 / Fintype.card G - 2 * (#A : ℝ) ^ 3 + (#A : ℝ) ^ 2 * Fintype.card G) ≤
      ∑ g : G, ((A.addConvolution A g : ℝ) - c) ^ 2 := by
  have hms := lev_sarkozy_mean_shift A c
  have h1lt : 1 < Fintype.card G := Fintype.one_lt_card
  have hN_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card G ≠ 0 by omega)
  have hN1_ne : (Fintype.card G : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast h1lt
    linarith
  have hident :
      1 / ((Fintype.card G : ℝ) - 1) *
          ((#A : ℝ) ^ 4 / Fintype.card G - 2 * (#A : ℝ) ^ 3 + (#A : ℝ) ^ 2 * Fintype.card G) =
        (#A : ℝ) ^ 2 * ((Fintype.card G : ℝ) - #A) ^ 2 /
          ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) := by
    field_simp
    ring
  have hnn : 0 ≤ (Fintype.card G : ℝ) * ((#A : ℝ) ^ 2 / Fintype.card G - c) ^ 2 := by positivity
  linarith

/-- **Lev–Sárközy inequality (`Set` version)**: for any subset `A` of a nontrivial finite abelian
group `G` and any real number `c`,
`1 / (|G| - 1) * (A.ncard ^ 4 / |G| - 2 * A.ncard ^ 3 + A.ncard ^ 2 * |G|) ≤ ∑ g, (r_A(g) - c)^2`,
stated via `Set.addRepCount` without requiring `[DecidableEq G]`. -/
theorem lev_sarkozy [Nontrivial G] (A : Set G) (c : ℝ) :
    1 / ((Fintype.card G : ℝ) - 1) *
        ((A.ncard : ℝ) ^ 4 / Fintype.card G - 2 * (A.ncard : ℝ) ^ 3 +
          (A.ncard : ℝ) ^ 2 * Fintype.card G) ≤
      ∑ g : G, ((Set.addRepCount A A g : ℝ) - c) ^ 2 := by
  classical
  let Af : Finset G := A.toFinset
  have hcoe : (Af : Set G) = A := Set.coe_toFinset A
  have hcard : A.ncard = #Af := by rw [← hcoe, Set.ncard_coe_finset]
  have hrep : ∀ g : G, Set.addRepCount A A g = Af.addConvolution Af g := fun g ↦ by
    rw [← hcoe, Set.addRepCount_coe]
  simp_rw [hcard, hrep]
  exact lev_sarkozy_finset Af c

end LevSarkozy

/-! ### 3. Chen's Lower Bound (`3 ≤ ZMod.ruzsaNumber m` for `m ≥ 4`) -/

/-- **Chen's lower bound**: for every modulus `m ≥ 4`, the modular Ruzsa number satisfies
`3 ≤ ZMod.ruzsaNumber m`. -/
theorem three_le_ruzsaNumber {m : ℕ} [NeZero m] (hm : 4 ≤ m) :
    3 ≤ ZMod.ruzsaNumber m := by
  by_contra hlt
  have hr : ZMod.ruzsaNumber m ≤ 2 := by omega
  have h1lt : Fact (1 < m) := ⟨by omega⟩
  obtain ⟨A, hA_basis⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m
  have hA2 : (A : Set (ZMod m)).IsBoundedAddBasis 2 := hA_basis.mono_bound hr
  rw [Set.isBoundedAddBasis_coe_iff] at hA2
  have hpt : ∀ n : ZMod m, ((A.addConvolution A n : ℝ) - 3 / 2) ^ 2 = 1 / 4 := fun n ↦ by
    have hn := hA2 n
    have hcases : A.addConvolution A n = 1 ∨ A.addConvolution A n = 2 := by omega
    rcases hcases with h | h <;> simp [h] <;> norm_num
  have hsum : ∑ n : ZMod m, ((A.addConvolution A n : ℝ) - 3 / 2) ^ 2 = (m : ℝ) / 4 := by
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hms := lev_sarkozy_mean_shift A (3 / 2)
  rw [hsum, ZMod.card] at hms
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have hclear_real :
      4 * (#A : ℝ) ^ 2 * ((m : ℝ) - #A) ^ 2 +
          ((m : ℝ) - 1) * (2 * (#A : ℝ) ^ 2 - 3 * (m : ℝ)) ^ 2 ≤
        (m : ℝ) ^ 2 * ((m : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hms
      (show (0 : ℝ) ≤ 4 * (m : ℝ) * ((m : ℝ) - 1) by positivity)
    have hL :
        4 * (m : ℝ) * ((m : ℝ) - 1) *
            ((#A : ℝ) ^ 2 * ((m : ℝ) - #A) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) +
              (m : ℝ) * ((#A : ℝ) ^ 2 / (m : ℝ) - 3 / 2) ^ 2) =
          4 * (#A : ℝ) ^ 2 * ((m : ℝ) - #A) ^ 2 +
            ((m : ℝ) - 1) * (2 * (#A : ℝ) ^ 2 - 3 * (m : ℝ)) ^ 2 := by
      field_simp
      ring
    have hR : 4 * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) / 4) = (m : ℝ) ^ 2 * ((m : ℝ) - 1) := by
      ring
    linarith
  let kz : ℤ := #A
  let mz : ℤ := m
  have hclear_int :
      4 * kz ^ 2 * (mz - kz) ^ 2 + (mz - 1) * (2 * kz ^ 2 - 3 * mz) ^ 2 ≤
        mz ^ 2 * (mz - 1) := by
    have hcast :
        ((4 * kz ^ 2 * (mz - kz) ^ 2 + (mz - 1) * (2 * kz ^ 2 - 3 * mz) ^ 2 : ℤ) : ℝ) ≤
          ((mz ^ 2 * (mz - 1) : ℤ) : ℝ) := by
      dsimp [kz, mz]
      push_cast
      exact hclear_real
    exact_mod_cast hcast
  have hfact :
      2 * (4 * kz ^ 2 * (mz - kz) ^ 2 + (mz - 1) * (2 * kz ^ 2 - 3 * mz) ^ 2 -
          mz ^ 2 * (mz - 1)) =
        4 * mz * ((2 * mz - kz ^ 2 - 1) ^ 2 + (kz * (kz - 2)) ^ 2 - 1) := by
    ring
  have hmz4 : 4 ≤ mz := by dsimp [mz]; exact_mod_cast hm
  have hkz0 : 0 ≤ kz := Nat.cast_nonneg #A
  have hprod_nonpos : 4 * mz * ((2 * mz - kz ^ 2 - 1) ^ 2 + (kz * (kz - 2)) ^ 2 - 1) ≤ 0 := by
    linarith
  have hsq_le : (2 * mz - kz ^ 2 - 1) ^ 2 + (kz * (kz - 2)) ^ 2 ≤ 1 := by
    nlinarith
  rcases le_or_gt kz 2 with hk2 | hk3
  · nlinarith
  · have hprod_ge : 3 ≤ kz * (kz - 2) := by nlinarith
    nlinarith [sq_nonneg (2 * mz - kz ^ 2 - 1)]

/-! ### 4. Parity Bounds, Multiplicity Obstructions, and the Sándor–Yang Bound -/

section ParityAndBasisBounds

private lemma even_card_of_swap_closed {α : Type*} :
    ∀ n : ℕ, ∀ S : Finset (α × α), #S = n →
      (∀ p ∈ S, p.swap ∈ S) → (∀ p ∈ S, p.1 ≠ p.2) → Even #S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hswap hirr
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have hp_swap : p.swap ∈ S := hswap p hp
      have hne : p.swap ≠ p := fun h ↦ hirr p hp (congrArg Prod.fst h).symm
      let S' : Finset (α × α) := (S.erase p).erase p.swap
      have hp_swap_mem : p.swap ∈ S.erase p := Finset.mem_erase.mpr ⟨hne, hp_swap⟩
      have hcard_erase1 : #(S.erase p) = #S - 1 := Finset.card_erase_of_mem hp
      have hcard_erase2 : #S' = #(S.erase p) - 1 := Finset.card_erase_of_mem hp_swap_mem
      have h2le : 2 ≤ #S := by
        have hsub : {p, p.swap} ⊆ S := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hp
          · exact Finset.mem_singleton.mp hx' ▸ hp_swap
        exact (Finset.card_pair hne.symm).symm.trans_le (Finset.card_le_card hsub)
      have hS'_lt : #S' < n := by omega
      have hS'_swap : ∀ q ∈ S', q.swap ∈ S' := by
        intro q hq
        simp only [S', Finset.mem_erase] at hq ⊢
        exact ⟨fun h ↦ hq.2.1 (by simpa using congrArg Prod.swap h),
          fun h ↦ hq.1 (by rw [← h, Prod.swap_swap]), hswap q hq.2.2⟩
      have hS'_irr : ∀ q ∈ S', q.1 ≠ q.2 := fun q hq ↦
        hirr q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      have heven' : Even #S' := ih #S' hS'_lt S' rfl hS'_swap hS'_irr
      rw [show #S = #S' + 2 by omega]
      exact heven'.add ⟨1, rfl⟩

private lemma addConvolution_eq_diag_add_offDiag {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) :
    ∃ e : ℕ, Even e ∧ A.addConvolution A g = #{a ∈ A | a + a = g} + e := by
  let F : Finset (G × G) := (A ×ˢ A).filter fun p ↦ p.1 + p.2 = g
  let D : Finset (G × G) := F.filter fun p ↦ p.1 = p.2
  let O : Finset (G × G) := F.filter fun p ↦ ¬ p.1 = p.2
  have hpart : #D + #O = #F := Finset.card_filter_add_card_filter_not _
  have hD_card : #D = #{a ∈ A | a + a = g} := by
    refine Finset.card_nbij' (fun p ↦ p.1) (fun a ↦ (a, a)) ?_ ?_ (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · intro p hp
      simp only [D, F, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1.1, by rw [← hp.2] at hp; exact hp.1.2⟩
    · intro a ha
      simp only [D, F, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ha ⊢
      exact ⟨⟨⟨ha.1, ha.1⟩, ha.2⟩, trivial⟩
    · simp only [D, Finset.mem_coe, Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2
  have hO_even : Even #O := by
    refine even_card_of_swap_closed #O O rfl (fun p hp ↦ ?_)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    simp only [O, F, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, (add_comm p.2 p.1).trans hp.1.2⟩, Ne.symm hp.2⟩
  exact ⟨#O, hO_even, by rw [← Finset.card_add_eq, ← hpart, hD_card]⟩

/-- **Odd-representation count bound**: for any finite subset `A` of a finite abelian group `G`,
at most `#A` group elements `g : G` have odd self-convolution `A.addConvolution A g`, because
off-diagonal representations occur in symmetric pairs. -/
theorem card_filter_odd_addConvolution_le_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    #{g : G | Odd (A.addConvolution A g)} ≤ #A := by
  refine (Finset.card_le_card (t := A.image fun a ↦ a + a) fun g hg ↦ ?_).trans Finset.card_image_le
  rw [Finset.mem_filter] at hg
  obtain ⟨e, he, hconv⟩ := addConvolution_eq_diag_add_offDiag A g
  have hpos : 0 < #{a ∈ A | a + a = g} := by
    by_contra h0
    rw [hconv, show #{a ∈ A | a + a = g} = 0 by omega, zero_add] at hg
    exact (Nat.not_even_iff_odd.mpr hg.2) he
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

/-- **Exact odd-representation count for odd moduli**: when `m` is odd, doubling `a ↦ a + a` on
`ZMod m` is injective, so every `a ∈ A` contributes a unique diagonal solution and
`#{n : ZMod m | Odd (A.addConvolution A n)} = #A`. -/
theorem card_filter_odd_addConvolution_eq_card_of_odd {m : ℕ} [NeZero m] (hm : Odd m)
    (A : Finset (ZMod m)) :
    #{n : ZMod m | Odd (A.addConvolution A n)} = #A := by
  obtain ⟨t, rfl⟩ := hm
  have hinj : Function.Injective (fun a : ZMod (2 * t + 1) ↦ a + a) := by
    intro a b hab
    have hmul := congrArg (((t + 1 : ℕ) : ZMod (2 * t + 1)) * ·) hab
    have hkey : ∀ x : ZMod (2 * t + 1), ((t + 1 : ℕ) : ZMod (2 * t + 1)) * (x + x) = x := fun x ↦
      calc
        ((t + 1 : ℕ) : ZMod (2 * t + 1)) * (x + x)
          = (((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) + 1) * x := by push_cast; ring
        _ = x := by rw [ZMod.natCast_self, zero_add, one_mul]
    rwa [hkey a, hkey b] at hmul
  have heq_set : ({n : ZMod (2 * t + 1) | Odd (A.addConvolution A n)} : Finset _) =
      A.image (fun a ↦ a + a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    obtain ⟨e, he, hconv⟩ := addConvolution_eq_diag_add_offDiag A n
    rw [hconv]
    refine ⟨fun hodd ↦ ?_, ?_⟩
    · have hpos : 0 < #{a ∈ A | a + a = n} := by
        by_contra h0
        rw [show #{a ∈ A | a + a = n} = 0 by omega, zero_add] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) he
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    · rintro ⟨a, ha, rfl⟩
      have hdiag : ({b ∈ A | b + b = a + a} : Finset _) = {a} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hb ↦ hinj hb.2, fun hb ↦ ⟨hb ▸ ha, congrArg (fun x ↦ x + x) hb⟩⟩
      rw [hdiag, Finset.card_singleton]
      obtain ⟨u, rfl⟩ := he
      exact ⟨u, by ring⟩
  rw [heq_set, Finset.card_image_of_injective A hinj]

/-- **Unordered-pair lower bound for bounded additive bases**: if `(A : Set G).IsBoundedAddBasis r`
in a finite abelian group `G`, then `2 * Fintype.card G ≤ #A * (#A + 1)`. -/
theorem two_mul_card_le_card_mul_succ_of_isBoundedAddBasis {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {r : ℕ} (hA : (A : Set G).IsBoundedAddBasis r) :
    2 * Fintype.card G ≤ #A * (#A + 1) := by
  classical
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  have huniv : A + A = Finset.univ := Finset.eq_univ_iff_forall.mpr fun g ↦
    Finset.addConvolution_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA g).1)
  have hchoose := Finset.card_add_self_le_choose A
  rw [huniv, Finset.card_univ, Nat.choose_two_right, Nat.add_sub_cancel] at hchoose
  nlinarith [Nat.mul_div_le ((#A + 1) * #A) 2]

/-- **Quadratic lower bound `8 * |G| < (2 * #A + 1) ^ 2` for bounded additive bases**. -/
theorem eight_mul_card_lt_sq_of_isBoundedAddBasis {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {r : ℕ} (hA : (A : Set G).IsBoundedAddBasis r) :
    8 * Fintype.card G < (2 * #A + 1) ^ 2 := by
  nlinarith [two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA]

/-- **Elementary upper bound `#A ^ 2 ≤ r * |G|` for `r`-bounded additive bases**. -/
theorem card_sq_le_mul_card_of_isBoundedAddBasis {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {r : ℕ} (hA : (A : Set G).IsBoundedAddBasis r) :
    #A ^ 2 ≤ r * Fintype.card G := by
  classical
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  calc
    #A ^ 2 = ∑ g : G, A.addConvolution A g := (sum_addConvolution_self A).symm
    _ ≤ ∑ _g : G, r := Finset.sum_le_sum fun g _ ↦ (hA g).2
    _ = r * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Parity-centered mean-square upper bound**: for any `r`-bounded additive basis `A ⊆ G` with
`2 ≤ r` and `s = r / 2`, centering at `s + 1` yields
`∑ g, (r_A(g) - (s + 1)) ^ 2 ≤ |G| * (s - 1) ^ 2 + #A * (2 * s - 1)`. -/
theorem sum_addConvolution_sub_succ_half_sq_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} {r : ℕ} (hr : 2 ≤ r)
    (hA : (A : Set G).IsBoundedAddBasis r) :
    ∑ g : G, ((A.addConvolution A g : ℝ) - ((r / 2 : ℕ) + 1 : ℝ)) ^ 2 ≤
      (Fintype.card G : ℝ) * (((r / 2 : ℕ) : ℝ) - 1) ^ 2 +
        (#A : ℝ) * (2 * ((r / 2 : ℕ) : ℝ) - 1) := by
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  let s : ℕ := r / 2
  have hs1 : 1 ≤ s := by omega
  have hr_le : r ≤ 2 * s + 1 := by have := Nat.div_add_mod r 2; omega
  let OddSet : Finset G := Finset.univ.filter fun g ↦ Odd (A.addConvolution A g)
  have hodd_card : (#OddSet : ℝ) ≤ #A := by exact_mod_cast card_filter_odd_addConvolution_le_card A
  have hpt : ∀ g : G, ((A.addConvolution A g : ℝ) - ((s : ℝ) + 1)) ^ 2 ≤
      ((s : ℝ) - 1) ^ 2 + (if g ∈ OddSet then (1 : ℝ) else 0) * (2 * (s : ℝ) - 1) := by
    intro g
    have hbounds := hA g
    by_cases hodd : Odd (A.addConvolution A g)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hodd⟩)).elim]
      have h1 : (1 : ℝ) ≤ A.addConvolution A g := by exact_mod_cast hbounds.1
      have h2 : (A.addConvolution A g : ℝ) ≤ 2 * (s : ℝ) + 1 := by
        exact_mod_cast hbounds.2.trans hr_le
      nlinarith
    · rw [ite_eq_right_iff.mpr fun (h : g ∈ OddSet) ↦ (hodd (Finset.mem_filter.mp h).2).elim]
      obtain ⟨u, hu⟩ := Nat.not_odd_iff_even.mp hodd
      have h1 : (2 : ℝ) ≤ A.addConvolution A g := by
        exact_mod_cast (show 2 ≤ A.addConvolution A g by omega)
      have h2 : (A.addConvolution A g : ℝ) ≤ 2 * (s : ℝ) := by
        exact_mod_cast (show A.addConvolution A g ≤ 2 * s by omega)
      nlinarith
  have h2s : 0 ≤ 2 * (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    linarith
  calc
    ∑ g : G, ((A.addConvolution A g : ℝ) - ((s : ℝ) + 1)) ^ 2
      ≤ ∑ g : G, (((s : ℝ) - 1) ^ 2 +
          (if g ∈ OddSet then (1 : ℝ) else 0) * (2 * (s : ℝ) - 1)) :=
        Finset.sum_le_sum fun g _ ↦ hpt g
    _ = (Fintype.card G : ℝ) * ((s : ℝ) - 1) ^ 2 + (#OddSet : ℝ) * (2 * (s : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_mul, Finset.sum_boole]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ (Fintype.card G : ℝ) * ((s : ℝ) - 1) ^ 2 + (#A : ℝ) * (2 * (s : ℝ) - 1) := by nlinarith

/-- **Reusable parity-aware linear-envelope upper bound on additive energy**: if `(A : Set G)` is
an `r`-bounded additive basis and `i ^ 2 ≤ t * i + (if Odd i then bOdd else bEven)` holds on
`1 ≤ i ≤ r` with `bEven ≤ bOdd`, then
`∑ g, r_A(g) ^ 2 ≤ t * #A ^ 2 + bEven * |G| + (bOdd - bEven) * #A`. -/
theorem sum_sq_addConvolution_le_linear_of_isBoundedAddBasis {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A : Finset G} {r : ℕ}
    (hA : (A : Set G).IsBoundedAddBasis r) {t bEven bOdd : ℤ} (hb : bEven ≤ bOdd)
    (hpt : ∀ i ∈ Finset.Icc 1 r, (i : ℤ) ^ 2 ≤ t * (i : ℤ) + if Odd i then bOdd else bEven) :
    ∑ g : G, (A.addConvolution A g : ℤ) ^ 2 ≤
      t * (#A : ℤ) ^ 2 + bEven * (Fintype.card G : ℤ) + (bOdd - bEven) * (#A : ℤ) := by
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  let OddSet : Finset G := Finset.univ.filter fun g ↦ Odd (A.addConvolution A g)
  have hodd_card : (#OddSet : ℤ) ≤ #A := by exact_mod_cast card_filter_odd_addConvolution_le_card A
  have hsum_r : ∑ g : G, (A.addConvolution A g : ℤ) = (#A : ℤ) ^ 2 := by
    exact_mod_cast sum_addConvolution_self A
  have hterm : ∀ g : G, (A.addConvolution A g : ℤ) ^ 2 ≤
      t * (A.addConvolution A g : ℤ) + bEven +
        (if g ∈ OddSet then (1 : ℤ) else 0) * (bOdd - bEven) := by
    intro g
    have hbound := hpt (A.addConvolution A g) (Finset.mem_Icc.mpr (hA g))
    by_cases hodd : Odd (A.addConvolution A g)
    · simp only [hodd, ite_true] at hbound
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hodd⟩)).elim]
      linarith
    · simp only [hodd, ite_false] at hbound
      rw [ite_eq_right_iff.mpr fun (h : g ∈ OddSet) ↦ (hodd (Finset.mem_filter.mp h).2).elim]
      linarith
  calc
    ∑ g : G, (A.addConvolution A g : ℤ) ^ 2
      ≤ ∑ g : G, (t * (A.addConvolution A g : ℤ) + bEven +
          (if g ∈ OddSet then (1 : ℤ) else 0) * (bOdd - bEven)) :=
        Finset.sum_le_sum fun g _ ↦ hterm g
    _ = t * (#A : ℤ) ^ 2 + bEven * (Fintype.card G : ℤ) + (#OddSet : ℤ) * (bOdd - bEven) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_r,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_boole]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]; ring
    _ ≤ t * (#A : ℤ) ^ 2 + bEven * (Fintype.card G : ℤ) + (bOdd - bEven) * (#A : ℤ) := by nlinarith

/-- **Multiplicity-profile necessary conditions for `r`-bounded modular additive bases**: if
`A ⊆ ZMod m` (`m ≥ 2`) is an `r`-bounded additive basis, its multiplicity histogram
`f i = #{n : ZMod m | r_A(n) = i}` on `1 ≤ i ≤ r` satisfies the partition, sum, parity (with
equality for odd `m`), and quotient-remainder energy constraints. -/
theorem exists_multiplicity_profile_of_isBoundedAddBasis {m r : ℕ} [NeZero m] (hm : 2 ≤ m)
    {A : Finset (ZMod m)} (hA : (A : Set (ZMod m)).IsBoundedAddBasis r) :
    2 * m ≤ #A * (#A + 1) ∧
      #A ^ 2 ≤ r * m ∧
      ∃ f : ℕ → ℕ,
        (∑ i ∈ Finset.Icc 1 r, f i = m) ∧
        (∑ i ∈ Finset.Icc 1 r, i * f i = #A ^ 2) ∧
        (∑ i ∈ (Finset.Icc 1 r).filter Odd, f i ≤ #A) ∧
        (Odd m → ∑ i ∈ (Finset.Icc 1 r).filter Odd, f i = #A) ∧
        #A ^ 2 + ((#A ^ 2 - #A) / (m - 1)) ^ 2 * (m - 1) +
            (2 * ((#A ^ 2 - #A) / (m - 1)) + 1) * ((#A ^ 2 - #A) % (m - 1)) ≤
          ∑ i ∈ Finset.Icc 1 r, i ^ 2 * f i := by
  have h1lt : Fact (1 < m) := ⟨by omega⟩
  have hcard1 : 2 * m ≤ #A * (#A + 1) := by
    simpa [ZMod.card] using two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA
  have hcard2 : #A ^ 2 ≤ r * m := by
    simpa [ZMod.card] using card_sq_le_mul_card_of_isBoundedAddBasis hA
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  let f : ℕ → ℕ := fun i ↦ #{n : ZMod m | A.addConvolution A n = i}
  have hmem_Icc : ∀ n : ZMod m, A.addConvolution A n ∈ Finset.Icc 1 r :=
    fun n ↦ Finset.mem_Icc.mpr (hA n)
  have hsum_f : ∑ i ∈ Finset.Icc 1 r, f i = m := by
    dsimp [f]
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_eq_self.mpr fun n _ ↦ hmem_Icc n, Finset.card_univ, ZMod.card]
  have hsum_weight : ∀ g : ℕ → ℕ,
      ∑ i ∈ Finset.Icc 1 r, g i * f i = ∑ n : ZMod m, g (A.addConvolution A n) := fun g ↦
    calc
      ∑ i ∈ Finset.Icc 1 r, g i * f i
        = ∑ i ∈ Finset.Icc 1 r, ∑ n ∈ Finset.univ.filter (fun n ↦ A.addConvolution A n = i),
            g (A.addConvolution A n) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_congr rfl fun n hn ↦ congrArg g (Finset.mem_filter.mp hn).2,
            Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ n : ZMod m, g (A.addConvolution A n) :=
          Finset.sum_fiberwise_of_maps_to (fun n _ ↦ hmem_Icc n)
            (fun n ↦ g (A.addConvolution A n))
  have hsum_odd_eq : ∑ i ∈ (Finset.Icc 1 r).filter Odd, f i =
      #{n : ZMod m | Odd (A.addConvolution A n)} := by
    dsimp [f]; rw [Finset.sum_card_fiberwise_eq_card_filter]; congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmem_Icc n, h⟩⟩
  refine ⟨hcard1, hcard2, f, hsum_f,
    (hsum_weight fun i ↦ i).trans (sum_addConvolution_self A), ?_, ?_, ?_⟩
  · rw [hsum_odd_eq]; exact card_filter_odd_addConvolution_le_card A
  · intro hodd_m; rw [hsum_odd_eq]; exact card_filter_odd_addConvolution_eq_card_of_odd hodd_m A
  · rw [hsum_weight fun i ↦ i ^ 2]
    simpa [ZMod.card] using sum_sq_addConvolution_ge_quot_rem A

end ParityAndBasisBounds

/-! ### 5. Proof of the Sándor–Yang Lower Bound and the Stability Conjecture -/

section SandorYang

private def SandorYangPairObstruction (m k : ℕ) : Prop :=
  2 * m ≤ k * (k + 1) → k ^ 2 ≤ 5 * m →
    let mz : ℤ := m
    let kz : ℤ := k
    min (6 * kz ^ 2 - 8 * mz + 3 * kz)
        (min (5 * kz ^ 2 - 4 * mz + 4 * kz) (7 * kz ^ 2 - 10 * mz + 4 * kz)) <
      max (max (kz ^ 2 + 3 * (kz ^ 2 - kz) - 2 * (mz - 1))
               (kz ^ 2 + 5 * (kz ^ 2 - kz) - 6 * (mz - 1)))
          (max (kz ^ 2 + 7 * (kz ^ 2 - kz) - 12 * (mz - 1))
               (kz ^ 2 + 9 * (kz ^ 2 - kz) - 20 * (mz - 1)))

private instance instDecidableSandorYangPairObstruction (m k : ℕ) :
    Decidable (SandorYangPairObstruction m k) := by
  unfold SandorYangPairObstruction; infer_instance

private lemma sandorYang_pair_obstruction_46_59 :
    ∀ m ∈ Finset.Icc 46 59, ∀ k ∈ Finset.Icc 10 19, SandorYangPairObstruction m k := by decide

private lemma sandorYang_pair_obstruction_60_73 :
    ∀ m ∈ Finset.Icc 60 73, ∀ k ∈ Finset.Icc 10 19, SandorYangPairObstruction m k := by decide

/-- **Algebraic non-existence of `5`-bounded additive bases beyond `45`**: for every modulus
`m > 45`, no subset `A : Finset (ZMod m)` satisfies `(A : Set (ZMod m)).IsBoundedAddBasis 5`. -/
theorem not_exists_isBoundedAddBasis_five_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ¬ ∃ A : Finset (ZMod m), (A : Set (ZMod m)).IsBoundedAddBasis 5 := by
  rintro ⟨A, hA⟩
  let k : ℕ := #A
  have hcard_low : 2 * m ≤ k * (k + 1) := by
    simpa [k, ZMod.card] using two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA
  have hcard_high : k ^ 2 ≤ 5 * m := by
    simpa [k, ZMod.card] using card_sq_le_mul_card_of_isBoundedAddBasis hA
  let E : ℤ := ∑ n : ZMod m, (A.addConvolution A n : ℤ) ^ 2
  let kz : ℤ := k
  let mz : ℤ := m
  have hU1 : E ≤ 6 * kz ^ 2 - 8 * mz + 3 * kz := by
    have h := sum_sq_addConvolution_le_linear_of_isBoundedAddBasis hA
      (t := 6) (bEven := -8) (bOdd := -5) (by decide) (by decide)
    rw [ZMod.card] at h; dsimp [E, kz, mz, k] at h ⊢; linarith
  have hU2 : E ≤ 5 * kz ^ 2 - 4 * mz + 4 * kz := by
    have h := sum_sq_addConvolution_le_linear_of_isBoundedAddBasis hA
      (t := 5) (bEven := -4) (bOdd := 0) (by decide) (by decide)
    rw [ZMod.card] at h; dsimp [E, kz, mz, k] at h ⊢; linarith
  have hU3 : E ≤ 7 * kz ^ 2 - 10 * mz + 4 * kz := by
    have h := sum_sq_addConvolution_le_linear_of_isBoundedAddBasis hA
      (t := 7) (bEven := -10) (bOdd := -6) (by decide) (by decide)
    rw [ZMod.card] at h; dsimp [E, kz, mz, k] at h ⊢; linarith
  have hL : ∀ q : ℤ, kz ^ 2 + (2 * q + 1) * (kz ^ 2 - kz) - q * (q + 1) * (mz - 1) ≤ E :=
    fun q ↦ by simpa [E, kz, mz, k, ZMod.card] using sum_sq_addConvolution_ge_linear A q
  rcases le_or_gt 74 m with hm74 | hm73
  · have hL2 := hL 2
    have hmz74 : 74 ≤ mz := by dsimp [mz]; exact_mod_cast hm74
    have hk_sq : kz ^ 2 ≤ 5 * mz := by dsimp [kz, mz, k]; exact_mod_cast hcard_high
    have hlin : mz + 3 ≤ 4 * kz := by linarith
    nlinarith [show (mz + 3) ^ 2 ≤ 16 * kz ^ 2 by nlinarith]
  · have hk10 : 10 ≤ k := by
      by_contra hlt; have : k ≤ 9 := by omega
      have : k * (k + 1) ≤ 90 := by nlinarith
      omega
    have hk19 : k ≤ 19 := by
      by_contra hgt; have : 20 ≤ k := by omega
      have : 400 ≤ k ^ 2 := by nlinarith
      omega
    have hk_mem : k ∈ Finset.Icc 10 19 := Finset.mem_Icc.mpr ⟨hk10, hk19⟩
    have hobs : SandorYangPairObstruction m k := by
      rcases le_or_gt m 59 with hm59 | hm60
      · exact sandorYang_pair_obstruction_46_59 m (Finset.mem_Icc.mpr ⟨by omega, hm59⟩) k hk_mem
      · exact sandorYang_pair_obstruction_60_73 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) k hk_mem
    have hstrict := hobs hcard_low hcard_high
    dsimp only at hstrict
    have hE_le : E ≤ min (6 * kz ^ 2 - 8 * mz + 3 * kz)
        (min (5 * kz ^ 2 - 4 * mz + 4 * kz) (7 * kz ^ 2 - 10 * mz + 4 * kz)) :=
      le_min hU1 (le_min hU2 hU3)
    have hE_ge :
        max (max (kz ^ 2 + 3 * (kz ^ 2 - kz) - 2 * (mz - 1))
                 (kz ^ 2 + 5 * (kz ^ 2 - kz) - 6 * (mz - 1)))
            (max (kz ^ 2 + 7 * (kz ^ 2 - kz) - 12 * (mz - 1))
                 (kz ^ 2 + 9 * (kz ^ 2 - kz) - 20 * (mz - 1))) ≤ E :=
      max_le (max_le (by simpa using hL 1) (by simpa using hL 2))
        (max_le (by simpa using hL 3) (by simpa using hL 4))
    exact lt_irrefl E ((hE_le.trans_lt hstrict).trans_le hE_ge)

/-- **Sándor–Yang lower bound**: for every modulus `m > 45`, `6 ≤ ZMod.ruzsaNumber m`. -/
theorem six_le_ruzsaNumber_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    6 ≤ ZMod.ruzsaNumber m := by
  by_contra hlt
  obtain ⟨A, hA⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m
  exact not_exists_isBoundedAddBasis_five_of_gt_45 hm ⟨A, hA.mono_bound (by omega)⟩

/-- **Eventual stability conjecture for modular Ruzsa numbers** (Ding–Li–Li–Niu–Zhao,
`arXiv:2606.11069`): for every modulus `m ≥ 40`, the modular Ruzsa number equals `6`. -/
@[expose] def RuzsaSixFromFortyConjecture : Prop :=
  ∀ (m : ℕ) [NeZero m], 40 ≤ m → ZMod.ruzsaNumber m = 6

/-- Definitional unfolding of `RuzsaSixFromFortyConjecture`. -/
theorem ruzsaSixFromFortyConjecture_def :
    RuzsaSixFromFortyConjecture = (∀ (m : ℕ) [NeZero m], 40 ≤ m → ZMod.ruzsaNumber m = 6) :=
  rfl

/-- Logical characterization of `RuzsaSixFromFortyConjecture`. -/
@[grind =]
theorem ruzsaSixFromFortyConjecture_iff :
    RuzsaSixFromFortyConjecture ↔ ∀ (m : ℕ) [NeZero m], 40 ≤ m → ZMod.ruzsaNumber m = 6 :=
  Iff.rfl

end SandorYang

end Papers.arxiv_2606_11069
