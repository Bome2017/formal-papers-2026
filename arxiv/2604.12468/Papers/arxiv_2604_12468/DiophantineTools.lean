module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadrita Paul, Anwesh Ray,
   "Multivariable automatic arrays and transcendence", arXiv:2604.12468 (v4),
   https://arxiv.org/abs/2604.12468v4. Original paper copyright (c) 2026 Aadrita Paul, Anwesh Ray
   (retained under license), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   disclaimer of warranties; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensor is implied. See
   Papers/arxiv_2604_12468/README.md. -/

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.DiophantineApproximation.Roth
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.NumberTheory.Height.Rat

/-!
# Diophantine Approximation Tools, Euclidean Multiplicative Height, and the Subspace Theorem

This module formalizes the Diophantine approximation preliminaries of Paul and Ray,
*Multivariable automatic arrays and transcendence* (`arXiv:2604.12468v4`, Section 3):

1. **One-dimensional rational approximation (Dirichlet and Roth)**:
   - Dirichlet's theorem for arbitrary real cutoff $Q \ge 1$ (`exists_int_div_abs_sub_le`),
     producing integers $p, q$ with $1 \le q \le Q$ and $|\alpha - p / q| \le 1 / (q Q)$.
   - Finiteness for rational targets (`finite_rat_abs_sub_lt_inv_den_sq`,
     `setOf_abs_zero_sub_lt_inv_den_sq`, `setOf_exists_int_nat_zero_sub_div_lt_inv_sq`,
     `erratum_dirichlet_zero_not_infinite`) together with the irrational hypothesis needed for
     infinitely many quadratic approximations $|\alpha - r| < 1 / \mathrm{den}(r)^2$
     (`infinite_rat_abs_sub_lt_inv_sq`).
   - Roth's theorem in both reduced-rational form (`finite_rat_abs_sub_lt_inv_den_rpow`) and
     unreduced integer-natural pair form (`finite_int_nat_abs_sub_div_lt_inv_rpow`).
2. **Degree-normalized absolute values, product formula, and Euclidean multiplicative height**:
   - The place type `Place` (`InfinitePlace K ⊕ FinitePlace K`), its injection
     `placeToAbsoluteValue` (`placeToAbsoluteValue_injective`), and the
     $[K : \mathbb{Q}]$-normalized place value `normPlaceAbs` with real, complex, and prime-ideal
     characterizations (`normPlaceAbs_inl_of_isReal`, `normPlaceAbs_inl_eq_abs_embedding_of_isReal`,
     `normPlaceAbs_inl_of_isComplex`, `normPlaceAbs_inl_eq_norm_embedding_of_isComplex`,
     `normPlaceAbs_inl_eq_norm_conjugate_embedding_of_isComplex`,
     `normPlaceAbs_inr_coe_ringOfIntegers`).
   - The number-field product formula in split and `finprod` forms
     (`prod_mul_finprod_normPlaceAbs_eq_one`, `finprod_normPlaceAbs_eq_one`).
   - The local Euclidean/sup vector norm `normPlaceVec`, the multiplicative height
     `euclidMulHeight`, projective scaling invariance (`euclidMulHeight_smul`), two-sided
     comparison bounds against `Height.mulHeight` (`mulHeight_rpow_le_euclidMulHeight`,
     `euclidMulHeight_le_sqrt_mul_mulHeight_rpow`), finite-support product reduction
     (`prod_normPlaceVec_eq_euclidMulHeight_of_outside_eq_one`), and specializations to
     $K = \mathbb{Q}$ (`rat_euclidMulHeight_intCast_le_sqrt_sum_sq`,
     `rat_iSup_abs_le_euclidMulHeight_intCast_of_gcd_eq_one`,
     `rat_mulHeight₁_div_le_euclidMulHeight`, `rat_abs_div_le_euclidMulHeight`).
3. **Schlickewei–Schmidt Subspace Theorem for Euclidean multiplicative height**:
   - The normalized $S$-adic approximation product `euclidApproxProd`, its scaling invariance
     (`euclidApproxProd_smul`), and the Subspace Theorem `subspace_theorem_euclidHeight` deduced
     from `NumberField.schmidt_subspace_theorem` and `Northcott.finite_le`.

## Main declarations

- `exists_int_div_abs_sub_le`, `infinite_rat_abs_sub_lt_inv_sq`,
  `finite_rat_abs_sub_lt_inv_den_sq`, `erratum_dirichlet_zero_not_infinite`
- `finite_rat_abs_sub_lt_inv_den_rpow`, `finite_int_nat_abs_sub_div_lt_inv_rpow`
- `Place`, `normPlaceAbs`, `finprod_normPlaceAbs_eq_one`, `normPlaceVec`, `euclidMulHeight`,
  `euclidMulHeight_smul`, `mulHeight_rpow_le_euclidMulHeight`,
  `euclidMulHeight_le_sqrt_mul_mulHeight_rpow`
- `rat_euclidMulHeight_intCast_le_sqrt_sum_sq`,
  `rat_iSup_abs_le_euclidMulHeight_intCast_of_gcd_eq_one`, `rat_abs_div_le_euclidMulHeight`
- `euclidApproxProd`, `subspace_theorem_euclidHeight`

## Source correspondence

Corresponds to Section 3 (`v4.tex`, lines 522–612) of `arXiv:2604.12468v4`:
- Subsection 3.1 (Dirichlet's theorem, lines 530–539): `exists_int_div_abs_sub_le`,
  `infinite_rat_abs_sub_lt_inv_sq`, `finite_rat_abs_sub_lt_inv_den_sq`,
  `setOf_abs_zero_sub_lt_inv_den_sq`, `setOf_exists_int_nat_zero_sub_div_lt_inv_sq`,
  `erratum_dirichlet_zero_not_infinite`.
- Subsection 3.1 (Roth's theorem, lines 543–549): `finite_rat_abs_sub_lt_inv_den_rpow`,
  `finite_int_nat_abs_sub_div_lt_inv_rpow`.
- Subsection 3.2 (Normalized absolute values, product formula, and multiplicative height,
  lines 553–594): `Place`, `normPlaceAbs`, `normPlaceAbs_inl_of_isReal`,
  `normPlaceAbs_inl_eq_abs_embedding_of_isReal`, `normPlaceAbs_inl_of_isComplex`,
  `normPlaceAbs_inl_eq_norm_embedding_of_isComplex`,
  `normPlaceAbs_inl_eq_norm_conjugate_embedding_of_isComplex`,
  `normPlaceAbs_inr_coe_ringOfIntegers`, `prod_mul_finprod_normPlaceAbs_eq_one`,
  `finprod_normPlaceAbs_eq_one`, `normPlaceVec`, `euclidMulHeight`, `euclidMulHeight_smul`,
  `mulHeight_rpow_le_euclidMulHeight`, `euclidMulHeight_le_sqrt_mul_mulHeight_rpow`,
  `rat_euclidMulHeight_intCast_le_sqrt_sum_sq`,
  `rat_iSup_abs_le_euclidMulHeight_intCast_of_gcd_eq_one`.
- Subsection 3.3 (`\label{thm subspace}`, lines 595–612): `euclidApproxProd`,
  `subspace_theorem_euclidHeight`.

## Formalization Notes

- **Statement discrepancy in Subsection 3.1 (Dirichlet's theorem, second sentence, `v4.tex`
  lines 535–538 of `arXiv:2604.12468v4`)**: under the hypotheses $\alpha \in \mathbb{R}$ and
  $Q \ge 1$, the second sentence states `"In particular, there exist infinitely many rational
  numbers p/q such that |\alpha - p/q| < 1/q^2"` without assuming that $\alpha$ is irrational.
  When $\alpha = q_0 \in \mathbb{Q}$ is rational, only finitely many rational numbers $r \in
  \mathbb{Q}$ satisfy $|q_0 - r| < 1 / \mathrm{den}(r)^2$ (`finite_rat_abs_sub_lt_inv_den_sq`);
  for $\alpha = 0$, the set of such rational numbers (even allowing unreduced integer
  representations $p / q$ with $q \ge 1$) equals `{0}` (`setOf_abs_zero_sub_lt_inv_den_sq`,
  `setOf_exists_int_nat_zero_sub_div_lt_inv_sq`, `erratum_dirichlet_zero_not_infinite`). Adding the
  standard hypothesis `Irrational α` recovers the conclusion (`infinite_rat_abs_sub_lt_inv_sq`).
  This preliminary result is cited only for context in Section 3.1 and does not affect Section 4 or
  the main transcendence theorems.
-/

public section

namespace Papers.arxiv_2604_12468

open AbsoluteValue Finset Height IsDedekindDomain Module NumberField

private lemma finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (r : ℝ) :
    (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, f a ^ r := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

/-! ### One-dimensional Diophantine approximation: Dirichlet and Roth -/

/-- **Dirichlet's approximation theorem** for arbitrary real cutoff `Q ≥ 1`: for every `α : ℝ` and
every `Q : ℝ` with `1 ≤ Q`, there exist integers `p, q : ℤ` such that `1 ≤ q`, `(q : ℝ) ≤ Q`, and
`|α - p / q| ≤ 1 / (q * Q)`. -/
theorem exists_int_div_abs_sub_le (α : ℝ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ p q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Q) := by
  set N : ℕ := ⌊Q⌋₊
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  obtain ⟨p, q, hq_pos, hq_le_N, happrox⟩ :=
    Real.exists_int_int_abs_mul_sub_le α (Nat.floor_pos.mpr hQ)
  have hqR_pos : (0 : ℝ) < q := Int.cast_pos.mpr hq_pos
  have hq_le_Q : (q : ℝ) ≤ Q :=
    (show (q : ℝ) ≤ (N : ℝ) by exact_mod_cast hq_le_N).trans (Nat.floor_le hQ_pos.le)
  have hmul : |α - (p : ℝ) / (q : ℝ)| * (q : ℝ) = |(q : ℝ) * α - (p : ℝ)| := by
    have heq : (α - (p : ℝ) / (q : ℝ)) * (q : ℝ) = (q : ℝ) * α - (p : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ hqR_pos.ne', mul_comm]
    rw [← heq, abs_mul, abs_of_pos hqR_pos]
  refine ⟨p, q, hq_pos, hq_le_Q, ?_⟩
  rw [mul_comm (q : ℝ) Q, ← div_div, le_div_iff₀ hqR_pos, hmul]
  exact happrox.trans (one_div_le_one_div_of_le hQ_pos (Nat.lt_floor_add_one Q).le)

/-- For every rational number `q₀ : ℚ`, only finitely many rational numbers `r : ℚ` satisfy
`|q₀ - r| < 1 / r.den ^ 2`. -/
theorem finite_rat_abs_sub_lt_inv_den_sq (q₀ : ℚ) :
    {r : ℚ | |(q₀ : ℝ) - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2}.Finite := by
  refine (Rat.finite_rat_abs_sub_lt_one_div_den_sq q₀).subset fun r hr ↦ ?_
  rw [Set.mem_ofPred_eq] at hr ⊢
  have hr' : ((|q₀ - r| : ℚ) : ℝ) < ((1 / (r.den : ℚ) ^ 2 : ℚ) : ℝ) := by
    simpa [Rat.cast_abs, Rat.cast_sub] using hr
  exact Rat.cast_lt.mp hr'

/-- At `q₀ = 0`, the only rational number `r : ℚ` satisfying `|0 - r| < 1 / r.den ^ 2` is `0`. -/
theorem setOf_abs_zero_sub_lt_inv_den_sq :
    {r : ℚ | |(0 : ℝ) - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2} = {0} := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_sub, abs_neg]
  refine ⟨fun hr ↦ ?_, fun hr ↦ by subst hr; simp⟩
  by_contra hne
  have hnum1 : (1 : ℝ) ≤ |(r.num : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr hne)
  have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hden1 : (1 : ℝ) ≤ r.den := Nat.one_le_cast.mpr r.pos
  have hr_ge : 1 / (r.den : ℝ) ^ 2 ≤ |(r : ℝ)| := by
    calc 1 / (r.den : ℝ) ^ 2
        ≤ 1 / (r.den : ℝ) := one_div_le_one_div_of_le hden_pos (by nlinarith)
      _ ≤ |(r.num : ℝ)| / (r.den : ℝ) := div_le_div_of_nonneg_right hnum1 hden_pos.le
      _ = |(r : ℝ)| := by rw [Rat.cast_def, abs_div, abs_of_pos hden_pos]
  exact hr.not_ge hr_ge

/-- Even allowing arbitrary unreduced integer representations `p / q` with `1 ≤ q`, the set of
rational numbers `r : ℚ` represented as `r = p / q` with `|0 - p / q| < 1 / q ^ 2` is the
singleton `{0}`. -/
theorem setOf_exists_int_nat_zero_sub_div_lt_inv_sq :
    {r : ℚ | ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ (r : ℝ) = (p : ℝ) / (q : ℝ) ∧
      |(0 : ℝ) - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2} = {0} := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_sub, abs_neg]
  refine ⟨?_, fun hr ↦ ⟨0, 1, le_rfl, by simp [hr], by norm_num⟩⟩
  rintro ⟨p, q, hq1, hr_eq, hlt⟩
  by_cases hp : p = 0
  · rw [hp, Int.cast_zero, zero_div] at hr_eq
    exact_mod_cast hr_eq
  · exfalso
    have hp1 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hq1R : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
    have hge : 1 / (q : ℝ) ^ 2 ≤ |(p : ℝ) / (q : ℝ)| := by
      calc 1 / (q : ℝ) ^ 2
          ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq_pos (by nlinarith)
        _ ≤ |(p : ℝ)| / (q : ℝ) := div_le_div_of_nonneg_right hp1 hq_pos.le
        _ = |(p : ℝ) / (q : ℝ)| := by rw [abs_div, abs_of_pos hq_pos]
    exact hlt.not_ge hge

/-- Counterexample witnessing that at `α = 0`, neither the reduced-denominator set nor the
unreduced-representation set of rational numbers `p / q` satisfying `|0 - p / q| < 1 / q ^ 2` is
infinite. -/
theorem erratum_dirichlet_zero_not_infinite :
    ¬ {r : ℚ | |(0 : ℝ) - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2}.Infinite ∧
      ¬ {r : ℚ | ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ (r : ℝ) = (p : ℝ) / (q : ℝ) ∧
        |(0 : ℝ) - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2}.Infinite := by
  rw [setOf_abs_zero_sub_lt_inv_den_sq, setOf_exists_int_nat_zero_sub_div_lt_inv_sq]
  exact ⟨(Set.finite_singleton 0).not_infinite, (Set.finite_singleton 0).not_infinite⟩

/-- **Dirichlet's theorem (infinitely many quadratic rational approximations)**: for every
irrational `α : ℝ`, infinitely many rational numbers `r : ℚ` satisfy `|α - r| < 1 / r.den ^ 2`. -/
theorem infinite_rat_abs_sub_lt_inv_sq {α : ℝ} (hα : Irrational α) :
    {r : ℚ | |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2}.Infinite := by
  convert hα.infinite_rat_abs_sub_lt_inv_den_sq using 4 with r
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, one_div]

/-- **Roth's theorem (reduced rational form)**: for every real algebraic number `α` over `ℚ` and
every `ε > 0`, only finitely many rational numbers `r : ℚ` satisfy
`|α - r| < 1 / r.den ^ (2 + ε)`. -/
theorem finite_rat_abs_sub_lt_inv_den_rpow {α : ℝ} (hα : IsAlgebraic ℚ α) {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ (2 + ε)}.Finite := by
  refine (hα.finite_rat_abs_sub_le_den_rpow_neg hε).subset fun r hr ↦ ?_
  rw [Set.mem_ofPred_eq] at hr ⊢
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
  exact hr.le

/-- **Roth's theorem (unreduced integer-natural fraction form)**: for every irrational real
algebraic number `α` over `ℚ` and every `ε > 0`, only finitely many pairs `(p, q) ∈ ℤ × ℕ` with
`1 ≤ q` satisfy `|α - p / q| < 1 / q ^ (2 + ε)`. -/
theorem finite_int_nat_abs_sub_div_lt_inv_rpow {α : ℝ} (hα : IsAlgebraic ℚ α)
    (hα_irr : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    {pq : ℤ × ℕ | 1 ≤ pq.2 ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (2 + ε)}.Finite := by
  set S : Set ℚ := {r : ℚ | |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ (2 + ε)}
  have hS : S.Finite := finite_rat_abs_sub_lt_inv_den_rpow hα hε
  set A : Set (ℤ × ℕ) :=
    {pq : ℤ × ℕ | 1 ≤ pq.2 ∧ |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (2 + ε)}
  let f : ℤ × ℕ → ℚ × ℕ := fun pq ↦ ((pq.1 : ℚ) / (pq.2 : ℚ), pq.2)
  have hinj : Set.InjOn f A := by
    rintro ⟨p₁, q₁⟩ hpq₁ ⟨p₂, q₂⟩ _ heq
    simp only [f, Prod.mk.injEq] at heq
    obtain ⟨hdiv, rfl⟩ := heq
    have hq_ne : (q₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpq₁.1; omega)
    exact Prod.ext (Int.cast_injective ((div_left_inj₀ hq_ne).mp hdiv)) rfl
  have h2ε_pos : 0 < 2 + ε := by linarith
  refine (Set.Finite.biUnion hS fun r _ ↦ Set.Finite.prod (Set.finite_singleton r)
    (Set.finite_Icc 1 ⌊(|α - (r : ℝ)|⁻¹) ^ (2 + ε)⁻¹⌋₊)).subset ?_ |>.of_finite_image hinj
  rintro _ ⟨⟨p, q⟩, ⟨hq1, hlt⟩, rfl⟩
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hr_den_le : r.den ≤ q := by
    have hdvd := Rat.den_dvd p q
    rw [← Rat.intCast_div_eq_divInt] at hdvd
    exact Nat.le_of_dvd hq_pos (Int.natCast_dvd_natCast.mp hdvd)
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by simp [r]
  have hr_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hr_mem : r ∈ S := by
    rw [Set.mem_ofPred_eq, hr_cast]
    refine hlt.trans_le (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hr_pos _) ?_)
    exact Real.rpow_le_rpow hr_pos.le (Nat.cast_le.mpr hr_den_le) h2ε_pos.le
  have hdiff_pos : 0 < |α - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hα_irr.ne_rat r))
  have hq_pow_lt : (q : ℝ) ^ (2 + ε) < |α - (r : ℝ)|⁻¹ := by
    have hlt' : |α - (r : ℝ)| < ((q : ℝ) ^ (2 + ε))⁻¹ := by simpa [hr_cast, one_div] using hlt
    exact (lt_inv_comm₀ hdiff_pos (Real.rpow_pos_of_pos hqR_pos _)).mp hlt'
  have hq_le : q ≤ ⌊(|α - (r : ℝ)|⁻¹) ^ (2 + ε)⁻¹⌋₊ := by
    refine Nat.le_floor ?_
    calc (q : ℝ) = ((q : ℝ) ^ (2 + ε)) ^ (2 + ε)⁻¹ := by
          rw [← Real.rpow_mul hqR_pos.le, mul_inv_cancel₀ h2ε_pos.ne', Real.rpow_one]
      _ ≤ (|α - (r : ℝ)|⁻¹) ^ (2 + ε)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hqR_pos.le _) hq_pow_lt.le (inv_nonneg.mpr h2ε_pos.le)
  exact Set.mem_biUnion hr_mem ⟨rfl, hq1, hq_le⟩

/-! ### Normalized absolute values, product formula, and Euclidean multiplicative height -/

/-- The set of places `M(K)` of a number field `K`, represented as the disjoint union of its
infinite places and its finite places. -/
abbrev Place (K : Type*) [Field K] [NumberField K] : Type _ :=
  InfinitePlace K ⊕ FinitePlace K

/-- The underlying `ℝ`-valued absolute value on `K` associated to a place `v : Place K`. -/
def placeToAbsoluteValue {K : Type*} [Field K] [NumberField K] : Place K → AbsoluteValue K ℝ
  | .inl w => w.1
  | .inr w => w.1

@[simp, grind =]
theorem placeToAbsoluteValue_inl {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K) :
    placeToAbsoluteValue (.inl w : Place K) = w.1 := by
  rw [placeToAbsoluteValue]

@[simp, grind =]
theorem placeToAbsoluteValue_inr {K : Type*} [Field K] [NumberField K] (w : FinitePlace K) :
    placeToAbsoluteValue (.inr w : Place K) = w.1 := by
  rw [placeToAbsoluteValue]

/-- Distinct places in `Place K` induce distinct absolute values on `K`. -/
theorem placeToAbsoluteValue_injective {K : Type*} [Field K] [NumberField K] :
    Function.Injective (placeToAbsoluteValue (K := K)) := by
  have hne : ∀ (u : InfinitePlace K) (v : FinitePlace K), u.1 ≠ v.1 := fun u v huv ↦ by
    have h2 : v.1 (2 : K) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) v.1.map_one v.add_le (n := 2)
    rw [← huv, ← InfinitePlace.coe_apply] at h2
    linarith [show u (2 : K) = 2 by simpa using u.map_natCast 2]
  rintro (u₁ | v₁) (u₂ | v₂) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (hne u₁ v₂ h).elim
  · exact (hne u₂ v₁ h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

section NormPlaceAbs

variable (K : Type*) [Field K] [NumberField K]

/-- The `[K : ℚ]`-normalized place value `|x|_v` of `x : K` at a place `v : Place K`:
`(w x) ^ (w.mult / [K : ℚ])` at an infinite place `w`, and `(w x) ^ (1 / [K : ℚ])` at a finite
place `w`. -/
noncomputable def normPlaceAbs (v : Place K) (x : K) : ℝ :=
  match v with
  | .inl w => (w x) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ))
  | .inr w => (w x) ^ (1 / (Module.finrank ℚ K : ℝ))

theorem normPlaceAbs_def (v : Place K) (x : K) :
    normPlaceAbs K v x =
      match v with
      | .inl w => (w x) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ))
      | .inr w => (w x) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  cases v <;> rw [normPlaceAbs]

@[simp, grind =]
theorem normPlaceAbs_inl (w : InfinitePlace K) (x : K) :
    normPlaceAbs K (.inl w) x = (w x) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  rw [normPlaceAbs]

@[simp, grind =]
theorem normPlaceAbs_inr (w : FinitePlace K) (x : K) :
    normPlaceAbs K (.inr w) x = (w x) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  rw [normPlaceAbs]

/-- At a real infinite place `w` (`w.mult = 1`), `|x|_w = (w x) ^ (1 / [K : ℚ])`. -/
theorem normPlaceAbs_inl_of_isReal {w : InfinitePlace K} (hw : w.IsReal) (x : K) :
    normPlaceAbs K (.inl w) x = (w x) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  simp [hw.mult_eq_one]

/-- At a real infinite place `w` with associated real embedding `σ = embedding_of_isReal hw`,
`|x|_w = |σ(x)| ^ (1 / [K : ℚ])`. -/
theorem normPlaceAbs_inl_eq_abs_embedding_of_isReal {w : InfinitePlace K} (hw : w.IsReal)
    (x : K) :
    normPlaceAbs K (.inl w) x =
      |InfinitePlace.embedding_of_isReal hw x| ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  rw [normPlaceAbs_inl_of_isReal K hw, ← InfinitePlace.norm_embedding_of_isReal hw,
    Real.norm_eq_abs]

/-- At a complex infinite place `w` (`w.mult = 2`), `|x|_w = (w x) ^ (2 / [K : ℚ])`. -/
theorem normPlaceAbs_inl_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (x : K) :
    normPlaceAbs K (.inl w) x = (w x) ^ (2 / (Module.finrank ℚ K : ℝ)) := by
  simp [hw.mult_eq_two]

/-- At a complex infinite place `w` with complex embedding `σ = w.embedding`,
`|x|_w = ‖σ(x)‖ ^ (2 / [K : ℚ])`. -/
theorem normPlaceAbs_inl_eq_norm_embedding_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (x : K) :
    normPlaceAbs K (.inl w) x = ‖w.embedding x‖ ^ (2 / (Module.finrank ℚ K : ℝ)) := by
  rw [normPlaceAbs_inl_of_isComplex K hw, InfinitePlace.norm_embedding_eq]

/-- At a complex infinite place `w`, the conjugate embedding `σ̄ = conjugate w.embedding` yields
the same normalized place value `‖σ̄(x)‖ ^ (2 / [K : ℚ])`. -/
theorem normPlaceAbs_inl_eq_norm_conjugate_embedding_of_isComplex {w : InfinitePlace K}
    (hw : w.IsComplex) (x : K) :
    normPlaceAbs K (.inl w) x =
      ‖ComplexEmbedding.conjugate w.embedding x‖ ^ (2 / (Module.finrank ℚ K : ℝ)) := by
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
    normPlaceAbs_inl_eq_norm_embedding_of_isComplex K hw]

/-- At a finite place `w` corresponding to the nonzero prime ideal `𝔭 = w.maximalIdeal.asIdeal` of
`𝓞 K`, every nonzero `x : 𝓞 K` satisfies
`|x|_w = (N 𝔭) ^ (-ord_𝔭(x) / [K : ℚ])`. -/
theorem normPlaceAbs_inr_coe_ringOfIntegers (w : FinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    normPlaceAbs K (.inr w) (x : K) =
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
        (-(multiplicity w.maximalIdeal.asIdeal (Ideal.span {x}) : ℝ) /
          (Module.finrank ℚ K : ℝ)) := by
  have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  have hN_pos : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hw_eq : w (x : K) =
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
        (-(multiplicity w.maximalIdeal.asIdeal (Ideal.span {x}) : ℝ)) := by
    rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast]
    exact eq_inv_of_mul_eq_one_left hmul
  rw [normPlaceAbs_inr, hw_eq, ← Real.rpow_mul hN_pos.le, mul_one_div]

theorem normPlaceAbs_nonneg (v : Place K) (x : K) : 0 ≤ normPlaceAbs K v x := by
  cases v with
  | inl w => exact Real.rpow_nonneg (apply_nonneg w x) _
  | inr w => exact Real.rpow_nonneg (apply_nonneg w x) _

@[simp, grind =]
theorem normPlaceAbs_zero (v : Place K) : normPlaceAbs K v 0 = 0 := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  cases v with
  | inl w =>
    rw [normPlaceAbs_inl, map_zero, Real.zero_rpow (div_ne_zero w.mult_coe_ne_zero hd)]
  | inr w =>
    rw [normPlaceAbs_inr, map_zero, Real.zero_rpow (one_div_ne_zero hd)]

@[simp, grind =]
theorem normPlaceAbs_one (v : Place K) : normPlaceAbs K v 1 = 1 := by
  cases v <;> simp

theorem normPlaceAbs_mul (v : Place K) (x y : K) :
    normPlaceAbs K v (x * y) = normPlaceAbs K v x * normPlaceAbs K v y := by
  cases v with
  | inl w =>
    rw [normPlaceAbs_inl, map_mul, Real.mul_rpow (apply_nonneg w x) (apply_nonneg w y),
      normPlaceAbs_inl, normPlaceAbs_inl]
  | inr w =>
    rw [normPlaceAbs_inr, map_mul, Real.mul_rpow (apply_nonneg w x) (apply_nonneg w y),
      normPlaceAbs_inr, normPlaceAbs_inr]

@[simp, grind =]
theorem normPlaceAbs_neg (v : Place K) (x : K) :
    normPlaceAbs K v (-x) = normPlaceAbs K v x := by
  cases v with
  | inl w => simp [← InfinitePlace.norm_embedding_eq]
  | inr w => simp

theorem normPlaceAbs_pos {x : K} (hx : x ≠ 0) (v : Place K) : 0 < normPlaceAbs K v x := by
  cases v with
  | inl w => exact Real.rpow_pos_of_pos (InfinitePlace.pos_iff.mpr hx) _
  | inr w => exact Real.rpow_pos_of_pos (FinitePlace.pos_iff.mpr hx) _

variable {K}

/-- A nonzero element `x : K` has `normPlaceAbs K (.inr w) x = 1` at all but finitely many finite
places `w`. -/
theorem hasFiniteMulSupport_normPlaceAbs_inr {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun w : FinitePlace K ↦ normPlaceAbs K (.inr w) x) :=
  (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h1 ↦
    hw (by simp [normPlaceAbs_inr, h1] at *)

/-- A nonzero element `x : K` has `normPlaceAbs K v x = 1` at all but finitely many places
`v : Place K`. -/
theorem hasFiniteMulSupport_normPlaceAbs {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K ↦ normPlaceAbs K v x) :=
  TauCeti.hasFiniteMulSupport_sum_type (Set.toFinite _) (hasFiniteMulSupport_normPlaceAbs_inr hx)

/-- **Product formula** in split archimedean/nonarchimedean form for `normPlaceAbs`: for every
nonzero `x : K`,
`(∏ v : InfinitePlace K, |x|_v) * (∏ᶠ v : FinitePlace K, |x|_v) = 1`. -/
theorem prod_mul_finprod_normPlaceAbs_eq_one {x : K} (hx : x ≠ 0) :
    (∏ v : InfinitePlace K, normPlaceAbs K (.inl v) x) *
      (∏ᶠ v : FinitePlace K, normPlaceAbs K (.inr v) x) = 1 := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hinf : (∏ v : InfinitePlace K, normPlaceAbs K (.inl v) x) =
      (∏ v : InfinitePlace K, (v x) ^ v.mult) ^ (1 / d) := by
    rw [finset_prod_rpow _ _ (fun v _ ↦ pow_nonneg (apply_nonneg v x) _)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [normPlaceAbs_inl, ← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg v x), mul_one_div]
  have hfin_supp := FinitePlace.hasFiniteMulSupport hx
  have hfin : (∏ᶠ v : FinitePlace K, normPlaceAbs K (.inr v) x) =
      (∏ᶠ v : FinitePlace K, v x) ^ (1 / d) := by
    have hsub : Function.mulSupport (fun v : FinitePlace K ↦ normPlaceAbs K (.inr v) x) ⊆
        hfin_supp.toFinset := fun v hv ↦
      hfin_supp.mem_toFinset.mpr fun hv1 ↦ hv (by simp [normPlaceAbs_inr, hv1])
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦ hfin_supp.mem_toFinset.mpr hv),
      finset_prod_rpow _ _ (fun v _ ↦ apply_nonneg v x)]
    exact Finset.prod_congr rfl fun v _ ↦ normPlaceAbs_inr K v x
  rw [hinf, hfin, ← Real.mul_rpow
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (apply_nonneg v x) _)
    (finprod_nonneg fun v ↦ apply_nonneg v x),
    NumberField.prod_abs_eq_one hx, Real.one_rpow]

/-- **Product formula** over `Place K`: for every nonzero `x : K`,
`∏ᶠ v : Place K, normPlaceAbs K v x = 1`. -/
theorem finprod_normPlaceAbs_eq_one {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, normPlaceAbs K v x = 1 := by
  rw [TauCeti.finprod_sum_type _ (Set.toFinite _) (hasFiniteMulSupport_normPlaceAbs_inr hx),
    finprod_eq_prod_of_fintype]
  exact prod_mul_finprod_normPlaceAbs_eq_one hx

end NormPlaceAbs

/-! ### Local vector norms and Euclidean multiplicative height -/

section EuclidMulHeight

variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- The local vector norm `|x|_v` of a tuple `x : ι → K` at a place `v : Place K`:
`(∑ i, |x_i|_v ^ (2 d)) ^ (1 / (2 d))` at a real infinite place,
`(∑ i, |x_i|_v ^ d) ^ (1 / d)` at a complex infinite place, and
`⨆ i, |x_i|_v` at a finite place, where `d = [K : ℚ]`. -/
noncomputable def normPlaceVec (v : Place K) (x : ι → K) : ℝ :=
  match v with
  | .inl w =>
    have : Decidable w.IsReal := Classical.propDecidable _
    if w.IsReal then
      (∑ i, normPlaceAbs K (.inl w) (x i) ^ (2 * Module.finrank ℚ K)) ^
        (1 / (2 * (Module.finrank ℚ K : ℝ)))
    else
      (∑ i, normPlaceAbs K (.inl w) (x i) ^ Module.finrank ℚ K) ^
        (1 / (Module.finrank ℚ K : ℝ))
  | .inr w => ⨆ i, normPlaceAbs K (.inr w) (x i)

theorem normPlaceVec_def (v : Place K) (x : ι → K) :
    normPlaceVec K v x =
      match v with
      | .inl w =>
        have : Decidable w.IsReal := Classical.propDecidable _
        if w.IsReal then
          (∑ i, normPlaceAbs K (.inl w) (x i) ^ (2 * Module.finrank ℚ K)) ^
            (1 / (2 * (Module.finrank ℚ K : ℝ)))
        else
          (∑ i, normPlaceAbs K (.inl w) (x i) ^ Module.finrank ℚ K) ^
            (1 / (Module.finrank ℚ K : ℝ))
      | .inr w => ⨆ i, normPlaceAbs K (.inr w) (x i) := by
  cases v <;> rw [normPlaceVec]

/-- At a real infinite place `w`, `|x|_w = (∑ i, |x_i|_w ^ (2 d)) ^ (1 / (2 d))`. -/
theorem normPlaceVec_inl_of_isReal {w : InfinitePlace K} (hw : w.IsReal) (x : ι → K) :
    normPlaceVec K (.inl w) x =
      (∑ i, normPlaceAbs K (.inl w) (x i) ^ (2 * Module.finrank ℚ K)) ^
        (1 / (2 * (Module.finrank ℚ K : ℝ))) := by
  rw [normPlaceVec]
  simp [hw]

/-- At a complex infinite place `w`, `|x|_w = (∑ i, |x_i|_w ^ d) ^ (1 / d)`. -/
theorem normPlaceVec_inl_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (x : ι → K) :
    normPlaceVec K (.inl w) x =
      (∑ i, normPlaceAbs K (.inl w) (x i) ^ Module.finrank ℚ K) ^
        (1 / (Module.finrank ℚ K : ℝ)) := by
  have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  rw [normPlaceVec]
  simp [hnr]

@[simp, grind =]
theorem normPlaceVec_inr (w : FinitePlace K) (x : ι → K) :
    normPlaceVec K (.inr w) x = ⨆ i, normPlaceAbs K (.inr w) (x i) := by
  rw [normPlaceVec]

/-- On a nonempty index type `ι`, the finite-place vector norm equals the finset maximum
`max_i |x_i|_w`. -/
theorem normPlaceVec_inr_eq_sup' [Nonempty ι] (w : FinitePlace K) (x : ι → K) :
    normPlaceVec K (.inr w) x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ normPlaceAbs K (.inr w) (x i)) := by
  rw [normPlaceVec_inr]
  refine le_antisymm
    (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ normPlaceAbs K (.inr w) (x j)) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (f := fun j ↦ normPlaceAbs K (.inr w) (x j)) (Finite.bddAbove_range _) i)

/-- Unified Euclidean formula at any infinite place `w` (both real and complex):
`normPlaceVec K (.inl w) x = (√(∑ i, (w (x i)) ^ 2)) ^ (w.mult / [K : ℚ])`. -/
theorem normPlaceVec_inl_eq_sqrt_rpow (w : InfinitePlace K) (x : ι → K) :
    normPlaceVec K (.inl w) x =
      (Real.sqrt (∑ i, (w (x i)) ^ 2)) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  set d_nat : ℕ := Module.finrank ℚ K
  set d : ℝ := (d_nat : ℝ)
  have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hsum_nonneg : 0 ≤ ∑ i, (w (x i)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases w.isReal_or_isComplex with hw | hw
  · rw [normPlaceVec_inl_of_isReal K hw, hw.mult_eq_one, Nat.cast_one]
    have hterm : ∀ i : ι, normPlaceAbs K (.inl w) (x i) ^ (2 * d_nat) = (w (x i)) ^ 2 := fun i ↦ by
      rw [normPlaceAbs_inl_of_isReal K hw, ← Real.rpow_mul_natCast (apply_nonneg w (x i))]
      have hexp : (1 / d) * ((2 * d_nat : ℕ) : ℝ) = 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        change (1 / d) * (2 * d) = 2
        field_simp [hd_ne]
      rw [hexp, Real.rpow_two]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_nonneg]
    congr 1; ring
  · rw [normPlaceVec_inl_of_isComplex K hw, hw.mult_eq_two, Nat.cast_ofNat]
    have hterm : ∀ i : ι, normPlaceAbs K (.inl w) (x i) ^ d_nat = (w (x i)) ^ 2 := fun i ↦ by
      rw [normPlaceAbs_inl_of_isComplex K hw, ← Real.rpow_mul_natCast (apply_nonneg w (x i))]
      have hexp : (2 / d) * d = 2 := div_mul_cancel₀ 2 hd_ne
      rw [hexp, Real.rpow_two]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_nonneg]
    congr 1; ring

/-- At a real infinite place `w`, `normPlaceVec K (.inl w) x = (√(∑ i, (w (x i)) ^ 2)) ^ (1 / d)`.
-/
theorem normPlaceVec_inl_eq_sqrt_rpow_of_isReal {w : InfinitePlace K} (hw : w.IsReal)
    (x : ι → K) :
    normPlaceVec K (.inl w) x =
      (Real.sqrt (∑ i, (w (x i)) ^ 2)) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  rw [normPlaceVec_inl_eq_sqrt_rpow, hw.mult_eq_one, Nat.cast_one]

/-- At a complex infinite place `w`,
`normPlaceVec K (.inl w) x = (∑ i, (w (x i)) ^ 2) ^ (1 / d)`. -/
theorem normPlaceVec_inl_eq_sum_sq_rpow_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (x : ι → K) :
    normPlaceVec K (.inl w) x =
      (∑ i, (w (x i)) ^ 2) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  have hsum_nonneg : 0 ≤ ∑ i, (w (x i)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [normPlaceVec_inl_eq_sqrt_rpow, hw.mult_eq_two, Nat.cast_ofNat, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hsum_nonneg]
  congr 1; ring

/-- At a finite place `w`, `normPlaceVec K (.inr w) x = (⨆ i, w (x i)) ^ (1 / [K : ℚ])`. -/
theorem normPlaceVec_inr_eq_iSup_rpow (w : FinitePlace K) (x : ι → K) :
    normPlaceVec K (.inr w) x = (⨆ i, w (x i)) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < 1 / d := one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hd_inv : d⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
    simp [normPlaceVec_inr, Real.zero_rpow hd_inv]
  · rw [normPlaceVec_inr]
    refine le_antisymm
      (ciSup_le fun i ↦ Real.rpow_le_rpow (apply_nonneg w (x i))
        (le_ciSup (f := fun j ↦ w (x j)) (Finite.bddAbove_range _) i) hd_pos.le) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ w (x j))
    have hsup_eq : (⨆ j, w (x j)) = w (x i₀) :=
      le_antisymm (ciSup_le fun j ↦ hi₀ ▸ Finset.le_sup' (fun k ↦ w (x k)) (Finset.mem_univ j))
        (le_ciSup (f := fun j ↦ w (x j)) (Finite.bddAbove_range _) i₀)
    rw [hsup_eq]
    exact le_ciSup (f := fun j ↦ normPlaceAbs K (.inr w) (x j)) (Finite.bddAbove_range _) i₀

theorem normPlaceVec_nonneg (v : Place K) (x : ι → K) : 0 ≤ normPlaceVec K v x := by
  cases v with
  | inl w => rw [normPlaceVec_inl_eq_sqrt_rpow]; exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  | inr w => rw [normPlaceVec_inr]; exact Real.iSup_nonneg fun _ ↦ normPlaceAbs_nonneg K (.inr w) _

theorem normPlaceVec_pos {x : ι → K} (hx : x ≠ 0) (v : Place K) : 0 < normPlaceVec K v x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  cases v with
  | inl w =>
    rw [normPlaceVec_inl_eq_sqrt_rpow]
    refine Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ?_) _
    exact lt_of_lt_of_le (sq_pos_of_pos (InfinitePlace.pos_iff.mpr hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (w (x i))) (Finset.mem_univ i₀))
  | inr w =>
    rw [normPlaceVec_inr]
    exact lt_of_lt_of_le (normPlaceAbs_pos K hi₀ (.inr w))
      (le_ciSup (f := fun j ↦ normPlaceAbs K (.inr w) (x j)) (Finite.bddAbove_range _) i₀)

/-- Local homogeneity of `normPlaceVec`: scaling `x` by `c : K` multiplies `|x|_v` by `|c|_v`. -/
theorem normPlaceVec_smul (v : Place K) (c : K) (x : ι → K) :
    normPlaceVec K v (c • x) = normPlaceAbs K v c * normPlaceVec K v x := by
  cases v with
  | inl w =>
    rw [normPlaceVec_inl_eq_sqrt_rpow, normPlaceVec_inl_eq_sqrt_rpow, normPlaceAbs_inl]
    have hsum : (∑ i, (w ((c • x) i)) ^ 2) = (w c) ^ 2 * ∑ i, (w (x i)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (apply_nonneg w c),
      Real.mul_rpow (apply_nonneg w c) (Real.sqrt_nonneg _)]
  | inr w =>
    simp only [normPlaceVec_inr, Pi.smul_apply, smul_eq_mul, normPlaceAbs_mul]
    exact (Real.mul_iSup_of_nonneg (normPlaceAbs_nonneg K (.inr w) c) _).symm

/-- At an infinite place `w`, the sup norm `(⨆ i, w (x i)) ^ (w.mult / d)` is bounded above by the
Euclidean vector norm `normPlaceVec K (.inl w) x`. -/
theorem iSup_rpow_le_normPlaceVec_inl (w : InfinitePlace K) (x : ι → K) :
    (⨆ i, w (x i)) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) ≤ normPlaceVec K (.inl w) x := by
  rw [normPlaceVec_inl_eq_sqrt_rpow]
  refine Real.rpow_le_rpow (Real.iSup_nonneg fun i ↦ apply_nonneg w (x i)) ?_ (by positivity)
  refine Real.iSup_le (fun i ↦ ?_) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq (apply_nonneg w (x i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w (x j))) (Finset.mem_univ i))

/-- At an infinite place `w`, the Euclidean vector norm `normPlaceVec K (.inl w) x` is bounded above
by `(√(|ι|)) ^ (w.mult / d) * (⨆ i, w (x i)) ^ (w.mult / d)`. -/
theorem normPlaceVec_inl_le_sqrt_card_rpow_mul_iSup_rpow (w : InfinitePlace K) (x : ι → K) :
    normPlaceVec K (.inl w) x ≤
      (Real.sqrt (Fintype.card ι)) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
        (⨆ i, w (x i)) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  rw [normPlaceVec_inl_eq_sqrt_rpow,
    ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.iSup_nonneg fun i ↦ apply_nonneg w (x i))]
  refine Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ (by positivity)
  have hsup_nonneg : 0 ≤ ⨆ i, w (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg w (x i)
  rw [← Real.sqrt_sq hsup_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, (w (x i)) ^ 2
      ≤ ∑ _i : ι, (⨆ j, w (x j)) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (apply_nonneg w (x i))
          (le_ciSup (f := fun j ↦ w (x j)) (Finite.bddAbove_range _) i) 2
    _ = (Fintype.card ι : ℝ) * (⨆ j, w (x j)) ^ 2 := by simp

variable {K}

/-- The multiplicative Euclidean height `H(x) = ∏_{v ∈ M(K)} |x|_v` of a tuple `x : ι → K` over
a number field `K`. -/
noncomputable def euclidMulHeight (x : ι → K) : ℝ :=
  ∏ᶠ v : Place K, normPlaceVec K v x

theorem euclidMulHeight_def (x : ι → K) :
    euclidMulHeight x = ∏ᶠ v : Place K, normPlaceVec K v x := by
  rw [euclidMulHeight]

private lemma hasFiniteMulSupport_iSup_finitePlace {κ : Type*} [Finite κ] {x : κ → K}
    (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun w : FinitePlace K ↦ ⨆ i, w (x i)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty κ := ⟨i₀⟩
  have hS : ({i : κ | x i ≠ 0}).Finite := Set.toFinite _
  have hU : (⋃ i ∈ ({i : κ | x i ≠ 0} : Set κ),
      Function.mulSupport (fun w : FinitePlace K ↦ w (x i))).Finite :=
    hS.biUnion fun _ hi ↦ FinitePlace.hasFiniteMulSupport hi
  refine hU.subset fun w hw ↦ ?_
  by_contra hnot
  have hw_le : ∀ i : κ, w (x i) ≤ 1 := fun i ↦ by
    by_cases hi : x i = 0
    · simp [hi]
    · exact (not_not.mp fun hne ↦ hnot (Set.mem_biUnion hi hne)).le
  have hw_i0 : w (x i₀) = 1 := not_not.mp fun hne ↦ hnot (Set.mem_biUnion hi₀ hne)
  exact hw (le_antisymm (ciSup_le hw_le)
    (hw_i0 ▸ le_ciSup (f := fun j ↦ w (x j)) (Finite.bddAbove_range _) i₀))

/-- For a nonzero tuple `x : ι → K`, `normPlaceVec K (.inr w) x = 1` at all but finitely many
finite places `w`. -/
theorem hasFiniteMulSupport_normPlaceVec_inr {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun w : FinitePlace K ↦ normPlaceVec K (.inr w) x) :=
  (hasFiniteMulSupport_iSup_finitePlace hx).subset fun w hw h1 ↦
    hw (by dsimp only at h1 ⊢; rw [normPlaceVec_inr_eq_iSup_rpow, h1, Real.one_rpow])

/-- For a nonzero tuple `x : ι → K`, `normPlaceVec K v x = 1` at all but finitely many places
`v : Place K`. -/
theorem hasFiniteMulSupport_normPlaceVec {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K ↦ normPlaceVec K v x) :=
  TauCeti.hasFiniteMulSupport_sum_type (Set.toFinite _) (hasFiniteMulSupport_normPlaceVec_inr hx)

private lemma finprod_normPlaceVec_inr_eq_rpow {x : ι → K} (hx : x ≠ 0) :
    (∏ᶠ w : FinitePlace K, normPlaceVec K (.inr w) x) =
      (∏ᶠ w : FinitePlace K, ⨆ i, w (x i)) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  have hsupp := hasFiniteMulSupport_iSup_finitePlace hx
  have hsub2 : Function.mulSupport (fun v : FinitePlace K ↦ normPlaceVec K (.inr v) x) ⊆
      hsupp.toFinset := fun w hw ↦
    hsupp.mem_toFinset.mpr fun h1 ↦
      hw (by dsimp only at h1 ⊢; rw [normPlaceVec_inr_eq_iSup_rpow, h1, Real.one_rpow])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub2,
    finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦ hsupp.mem_toFinset.mpr hv),
    finset_prod_rpow _ _ (fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i))]
  exact Finset.prod_congr rfl fun v _ ↦ normPlaceVec_inr_eq_iSup_rpow K v x

/-- Split archimedean/nonarchimedean product decomposition of `euclidMulHeight x` for `x ≠ 0`. -/
theorem euclidMulHeight_eq_prod_mul_finprod {x : ι → K} (hx : x ≠ 0) :
    euclidMulHeight x =
      (∏ w : InfinitePlace K, normPlaceVec K (.inl w) x) *
        (∏ᶠ w : FinitePlace K, normPlaceVec K (.inr w) x) := by
  rw [euclidMulHeight_def,
    TauCeti.finprod_sum_type _ (Set.toFinite _) (hasFiniteMulSupport_normPlaceVec_inr hx),
    finprod_eq_prod_of_fintype]

/-- If `normPlaceVec K (.inr w) x = 1` outside a finite set `Sfin` of finite places, then
`euclidMulHeight x` equals the finite product over `InfinitePlace K` and `Sfin`. -/
theorem prod_normPlaceVec_eq_euclidMulHeight_of_outside_eq_one {x : ι → K} (hx : x ≠ 0)
    (Sfin : Finset (FinitePlace K)) (hSfin : ∀ w ∉ Sfin, normPlaceVec K (.inr w) x = 1) :
    (∏ w : InfinitePlace K, normPlaceVec K (.inl w) x) *
      (∏ w ∈ Sfin, normPlaceVec K (.inr w) x) = euclidMulHeight x := by
  rw [euclidMulHeight_eq_prod_mul_finprod hx]
  congr 1
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ ?_
  by_contra hwS
  exact hw (hSfin w hwS)

theorem euclidMulHeight_pos {x : ι → K} (hx : x ≠ 0) : 0 < euclidMulHeight x := by
  rw [euclidMulHeight_eq_prod_mul_finprod hx]
  refine mul_pos (Finset.prod_pos fun w _ ↦ normPlaceVec_pos K hx (.inl w)) ?_
  rw [finprod_eq_prod _ (hasFiniteMulSupport_normPlaceVec_inr hx)]
  exact Finset.prod_pos fun w _ ↦ normPlaceVec_pos K hx (.inr w)

/-- **Projective scaling invariance** of `euclidMulHeight`: for every nonzero scalar `c : K` and
every tuple `x : ι → K`, `euclidMulHeight (c • x) = euclidMulHeight x`. -/
theorem euclidMulHeight_smul {c : K} (hc : c ≠ 0) (x : ι → K) :
    euclidMulHeight (c • x) = euclidMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [euclidMulHeight_def]
    simp_rw [normPlaceVec_smul]
    rw [finprod_mul_distrib (hasFiniteMulSupport_normPlaceAbs hc)
      (hasFiniteMulSupport_normPlaceVec hx), finprod_normPlaceAbs_eq_one hc, one_mul,
      ← euclidMulHeight_def]

private lemma prod_rpow_mult_div_finrank (c : ℝ) (hc : 0 ≤ c) :
    ∏ w : InfinitePlace K, c ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) = c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
    refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    exact Real.zero_rpow (div_ne_zero w₀.mult_coe_ne_zero hd)
  · rw [← Real.rpow_sum_of_pos hc_pos, ← Finset.sum_div]
    have hsum : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [hsum, div_self hd, Real.rpow_one]

/-- **Lower comparison bound** with Mathlib's `Height.mulHeight`: for every nonzero `x : ι → K`,
`Height.mulHeight x ^ (1 / [K : ℚ]) ≤ euclidMulHeight x`. -/
theorem mulHeight_rpow_le_euclidMulHeight {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight x ^ (1 / (Module.finrank ℚ K : ℝ)) ≤ euclidMulHeight x := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  rw [NumberField.mulHeight_eq hx, euclidMulHeight_eq_prod_mul_finprod hx,
    Real.mul_rpow (Finset.prod_nonneg fun v _ ↦ pow_nonneg
      (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
      (finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)),
    finprod_normPlaceVec_inr_eq_rpow hx]
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
  rw [finset_prod_rpow _ _
    (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)]
  refine Finset.prod_le_prod₀ (fun v _ ↦ Real.rpow_nonneg
    (pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _) _) fun v _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)),
    mul_one_div]
  exact iSup_rpow_le_normPlaceVec_inl K v x

/-- **Upper comparison bound** with Mathlib's `Height.mulHeight`: for every nonzero `x : ι → K`,
`euclidMulHeight x ≤ √(|ι|) * Height.mulHeight x ^ (1 / [K : ℚ])`. -/
theorem euclidMulHeight_le_sqrt_mul_mulHeight_rpow {x : ι → K} (hx : x ≠ 0) :
    euclidMulHeight x ≤
      Real.sqrt (Fintype.card ι) * Height.mulHeight x ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  rw [NumberField.mulHeight_eq hx, euclidMulHeight_eq_prod_mul_finprod hx,
    Real.mul_rpow (Finset.prod_nonneg fun v _ ↦ pow_nonneg
      (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
      (finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)),
    finprod_normPlaceVec_inr_eq_rpow hx, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
  calc ∏ v : InfinitePlace K, normPlaceVec K (.inl v) x
      ≤ ∏ v : InfinitePlace K,
          ((Real.sqrt (Fintype.card ι)) ^ ((v.mult : ℝ) / d) *
            (⨆ i, v (x i)) ^ ((v.mult : ℝ) / d)) :=
        Finset.prod_le_prod₀ (fun v _ ↦ normPlaceVec_nonneg K (.inl v) x)
          fun v _ ↦ normPlaceVec_inl_le_sqrt_card_rpow_mul_iSup_rpow K v x
    _ = (∏ v : InfinitePlace K, (Real.sqrt (Fintype.card ι)) ^ ((v.mult : ℝ) / d)) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ ((v.mult : ℝ) / d) := Finset.prod_mul_distrib
    _ = Real.sqrt (Fintype.card ι) *
          (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ (1 / d) := by
        rw [prod_rpow_mult_div_finrank (K := K) (Real.sqrt (Fintype.card ι))
          (Real.sqrt_nonneg _),
          finset_prod_rpow _ _
            (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)]
        congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)), mul_one_div]

/-- Every nonzero tuple `x : ι → K` has `1 ≤ euclidMulHeight x`. -/
theorem one_le_euclidMulHeight {x : ι → K} (hx : x ≠ 0) : 1 ≤ euclidMulHeight x :=
  (Real.one_le_rpow (Height.one_le_mulHeight x) (by positivity)).trans
    (mulHeight_rpow_le_euclidMulHeight hx)

end EuclidMulHeight

/-! ### Specializations of normalized places and Euclidean height to `K = ℚ` -/

section PlacesAndHeight

variable {ι : Type*} [Fintype ι]

/-- At the unique archimedean place of `ℚ`, the normalized place value is `|(x : ℝ)|`. -/
@[grind =]
theorem rat_normPlaceAbs_inl (w : InfinitePlace ℚ) (x : ℚ) :
    normPlaceAbs ℚ (.inl w) x = |(x : ℝ)| := by
  obtain rfl := Subsingleton.elim w Rat.infinitePlace
  rw [normPlaceAbs_inl, Rat.isReal_infinitePlace.mult_eq_one, Module.finrank_self,
    Nat.cast_one, div_one, Real.rpow_one, Rat.infinitePlace_apply, Rat.cast_abs]

/-- At any finite place `w` of `ℚ`, the normalized place value is `w x`. -/
@[grind =]
theorem rat_normPlaceAbs_inr (w : FinitePlace ℚ) (x : ℚ) :
    normPlaceAbs ℚ (.inr w) x = w x := by
  rw [normPlaceAbs_inr, Module.finrank_self, Nat.cast_one, div_one, Real.rpow_one]

/-- At the archimedean place of `ℚ`, `normPlaceVec` is the Euclidean `ℓ²` norm. -/
@[simp, grind =]
theorem rat_normPlaceVec_inl (w : InfinitePlace ℚ) (x : ι → ℚ) :
    normPlaceVec ℚ (.inl w) x = Real.sqrt (∑ i, (x i : ℝ) ^ 2) := by
  obtain rfl := Subsingleton.elim w Rat.infinitePlace
  rw [normPlaceVec_inl_eq_sqrt_rpow, Rat.isReal_infinitePlace.mult_eq_one,
    Module.finrank_self, Nat.cast_one, div_one, Real.rpow_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Rat.infinitePlace_apply, Rat.cast_abs, sq_abs]

/-- At any finite place `w` of `ℚ`, `normPlaceVec` is `⨆ i, w (x i)`. -/
@[grind =]
theorem rat_normPlaceVec_inr (w : FinitePlace ℚ) (x : ι → ℚ) :
    normPlaceVec ℚ (.inr w) x = ⨆ i, w (x i) := by
  simp [normPlaceVec_inr]

/-- For an integer tuple `x : ι → ℤ`, every finite place of `ℚ` has `|x|_w ≤ 1`. -/
theorem rat_normPlaceVec_inr_intCast_le_one (w : FinitePlace ℚ) (x : ι → ℤ) :
    normPlaceVec ℚ (.inr w) (fun i ↦ (x i : ℚ)) ≤ 1 := by
  rw [rat_normPlaceVec_inr]
  refine Real.iSup_le (fun i ↦ ?_) zero_le_one
  exact IsNonarchimedean.apply_intCast_le_one (f := w.1) (by simp) w.1.map_one
    (map_neg_eq_map w.1) w.add_le

/-- Over `ℚ`, `Height.mulHeight x ≤ euclidMulHeight x` for every nonzero `x : ι → ℚ`. -/
theorem rat_mulHeight_le_euclidMulHeight {x : ι → ℚ} (hx : x ≠ 0) :
    Height.mulHeight x ≤ euclidMulHeight x := by
  simpa [Module.finrank_self] using mulHeight_rpow_le_euclidMulHeight hx

/-- Over `ℚ`, `euclidMulHeight x ≤ √(|ι|) * Height.mulHeight x` for every nonzero `x : ι → ℚ`. -/
theorem rat_euclidMulHeight_le_sqrt_mul_mulHeight {x : ι → ℚ} (hx : x ≠ 0) :
    euclidMulHeight x ≤ Real.sqrt (Fintype.card ι) * Height.mulHeight x := by
  simpa [Module.finrank_self] using euclidMulHeight_le_sqrt_mul_mulHeight_rpow hx

/-- For every nonzero integer tuple `x : ι → ℤ`, the finite places contribute at most `1` to the
Euclidean multiplicative height, so `euclidMulHeight x ≤ √(∑ i, (x i) ^ 2)`. -/
theorem rat_euclidMulHeight_intCast_le_sqrt_sum_sq {x : ι → ℤ} (hx : x ≠ 0) :
    euclidMulHeight (fun i ↦ (x i : ℚ)) ≤ Real.sqrt (∑ i, (x i : ℝ) ^ 2) := by
  have hxQ : (fun i ↦ (x i : ℚ)) ≠ 0 := fun h ↦
    hx (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h i))
  rw [euclidMulHeight_eq_prod_mul_finprod hxQ,
    Fintype.prod_subsingleton _ Rat.infinitePlace, rat_normPlaceVec_inl]
  simp only [Rat.cast_intCast]
  have hfin_le : (∏ᶠ w : FinitePlace ℚ, normPlaceVec ℚ (.inr w)
      (fun i ↦ (x i : ℚ))) ≤ 1 := by
    rw [finprod_eq_prod _ (hasFiniteMulSupport_normPlaceVec_inr hxQ)]
    exact Finset.prod_le_one₀ (fun w _ ↦ normPlaceVec_nonneg ℚ (.inr w) _)
      fun w _ ↦ rat_normPlaceVec_inr_intCast_le_one w x
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hfin_le

/-- For a coprime integer tuple `x : ι → ℤ` (`Finset.univ.gcd x = 1`),
`⨆ i, |x i| ≤ euclidMulHeight (fun i ↦ (x i : ℚ))`. -/
theorem rat_iSup_abs_le_euclidMulHeight_intCast_of_gcd_eq_one {x : ι → ℤ}
    (hgcd : Finset.univ.gcd x = 1) :
    (⨆ i, |(x i : ℝ)|) ≤ euclidMulHeight (fun i ↦ (x i : ℚ)) := by
  have hx : x ≠ 0 := fun h0 ↦ by
    have hz : Finset.univ.gcd x = 0 := Finset.gcd_eq_zero_iff.mpr fun i _ ↦ congrFun h0 i
    exact zero_ne_one (hz.symm.trans hgcd)
  have hxQ : (fun i ↦ (x i : ℚ)) ≠ 0 := fun h ↦
    hx (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h i))
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine le_trans ?_ (rat_mulHeight_le_euclidMulHeight hxQ)
  rw [show Height.mulHeight (fun i ↦ (x i : ℚ)) = ((⨆ i, |x i| : ℤ) : ℝ) from
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd]
  refine ciSup_le fun i ↦ ?_
  rw [← Int.cast_abs]
  exact Int.cast_le.mpr (le_ciSup (f := fun j : ι ↦ |x j|) (Finite.bddAbove_range _) i)

/-- For any tuple `x : ι → ℚ` and coordinates `i, j : ι` with `x j ≠ 0`,
`Height.mulHeight₁ (x i / x j) ≤ euclidMulHeight x`. -/
theorem rat_mulHeight₁_div_le_euclidMulHeight {x : ι → ℚ} (i j : ι) (hxj : x j ≠ 0) :
    Height.mulHeight₁ (x i / x j) ≤ euclidMulHeight x :=
  (Height.mulHeight₁_div_le_mulHeight x i j).trans
    (rat_mulHeight_le_euclidMulHeight fun h ↦ hxj (congrFun h j))

/-- For any tuple `x : ι → ℚ` and coordinates `i, j : ι` with `x j ≠ 0`,
`|(x i : ℝ) / (x j : ℝ)| ≤ euclidMulHeight x`. -/
theorem rat_abs_div_le_euclidMulHeight {x : ι → ℚ} (i j : ι) (hxj : x j ≠ 0) :
    |(x i : ℝ) / (x j : ℝ)| ≤ euclidMulHeight x := by
  refine le_trans ?_ (rat_mulHeight₁_div_le_euclidMulHeight i j hxj)
  set q : ℚ := x i / x j
  rw [show (x i : ℝ) / (x j : ℝ) = (q : ℝ) by simp [q], Rat.mulHeight₁_eq_max]
  push_cast
  have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have hden1 : (1 : ℝ) ≤ q.den := Nat.one_le_cast.mpr q.pos
  calc |(q : ℝ)|
      = |(q.num : ℝ)| / (q.den : ℝ) := by
        rw [Rat.cast_def, abs_div, Nat.abs_cast]
    _ ≤ |(q.num : ℝ)| := div_le_self (abs_nonneg _) hden1
    _ ≤ max ((q.num.natAbs : ℕ) : ℝ) (q.den : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact le_max_left _ _

end PlacesAndHeight

/-! ### The Subspace Theorem for Euclidean multiplicative height -/

section SubspaceTheorem

variable (K : Type*) [Field K] [NumberField K]
variable {F ι : Type*} [Field F] [Algebra K F] [Fintype ι]

/-- The `[K : ℚ]`-normalized approximation product over `S = InfinitePlace K ∪ Sfin` with respect
to the local Euclidean/sup vector norms `normPlaceVec`:
`(∏ v : InfinitePlace K, ∏ i : ι, w_v(L_{v,i}(x)) ^ (v.mult / d) / |x|_v) *
 (∏ v ∈ Sfin, ∏ i : ι, w_v(L_{v,i}(x)) ^ (1 / d) / |x|_v)`. -/
noncomputable def euclidApproxProd (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : Place K → ι → Module.Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v : InfinitePlace K, ∏ i : ι,
      (w v.1 (L (.inl v) i fun j ↦ algebraMap K F (x j))) ^
        ((v.mult : ℝ) / (Module.finrank ℚ K : ℝ)) / normPlaceVec K (.inl v) x) *
    (∏ v ∈ Sfin, ∏ i : ι,
      (w v.1 (L (.inr v) i fun j ↦ algebraMap K F (x j))) ^
        (1 / (Module.finrank ℚ K : ℝ)) / normPlaceVec K (.inr v) x)

theorem euclidApproxProd_def (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : Place K → ι → Module.Dual F (ι → F)) (x : ι → K) :
    euclidApproxProd K Sfin w L x =
      (∏ v : InfinitePlace K, ∏ i : ι,
          (w v.1 (L (.inl v) i fun j ↦ algebraMap K F (x j))) ^
            ((v.mult : ℝ) / (Module.finrank ℚ K : ℝ)) / normPlaceVec K (.inl v) x) *
        (∏ v ∈ Sfin, ∏ i : ι,
          (w v.1 (L (.inr v) i fun j ↦ algebraMap K F (x j))) ^
            (1 / (Module.finrank ℚ K : ℝ)) / normPlaceVec K (.inr v) x) := by
  rw [euclidApproxProd]

theorem euclidApproxProd_nonneg (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : Place K → ι → Module.Dual F (ι → F)) (x : ι → K) :
    0 ≤ euclidApproxProd K Sfin w L x :=
  mul_nonneg
    (Finset.prod_nonneg fun v _ ↦ Finset.prod_nonneg fun _ _ ↦
      div_nonneg (Real.rpow_nonneg (apply_nonneg _ _) _) (normPlaceVec_nonneg K (.inl v) x))
    (Finset.prod_nonneg fun v _ ↦ Finset.prod_nonneg fun _ _ ↦
      div_nonneg (Real.rpow_nonneg (apply_nonneg _ _) _) (normPlaceVec_nonneg K (.inr v) x))

/-- Projective scaling invariance of `euclidApproxProd` when each `w v.1` lies over `v.1`. -/
theorem euclidApproxProd_smul {Sfin : Finset (FinitePlace K)}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : Place K → ι → Module.Dual F (ι → F))
    {c : K} (hc : c ≠ 0) {x : ι → K} :
    euclidApproxProd K Sfin w L (c • x) = euclidApproxProd K Sfin w L x := by
  have hsmul_alg : (fun j ↦ algebraMap K F ((c • x) j)) =
      algebraMap K F c • fun j ↦ algebraMap K F (x j) := by
    ext j; simp
  rw [euclidApproxProd_def, euclidApproxProd_def]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have := hwInf v
    rw [hsmul_alg, map_smul, smul_eq_mul, map_mul, LiesOver.apply_algebraMap v.1,
      Real.mul_rpow (v.1.nonneg c) (apply_nonneg _ _), normPlaceVec_smul, normPlaceAbs_inl,
      InfinitePlace.coe_apply]
    exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos (v.1.pos hc) _).ne'
  · refine Finset.prod_congr rfl fun v hv ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have := hwFin v hv
    rw [hsmul_alg, map_smul, smul_eq_mul, map_mul, LiesOver.apply_algebraMap v.1,
      Real.mul_rpow (v.1.nonneg c) (apply_nonneg _ _), normPlaceVec_smul, normPlaceAbs_inr,
      FinitePlace.coe_apply]
    exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos (v.1.pos hc) _).ne'

variable {K}

private lemma exists_finset_proper_covering_mulHeight_le (hι : 2 ≤ Fintype.card ι) (B : ℝ) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → Height.mulHeight x ≤ B → ∃ W ∈ T, x ∈ W := by
  classical
  have hfin : {p : Projectivization K (ι → K) | Projectivization.mulHeight p ≤ B}.Finite :=
    Northcott.finite_le B
  refine ⟨hfin.toFinset.image (fun p ↦ Submodule.span K ({p.rep} : Set (ι → K))),
    fun W hW ↦ ?_, fun x hx hB ↦ ?_⟩
  · rcases Finset.mem_image.mp hW with ⟨p, -, rfl⟩
    intro htop
    have hle : Module.finrank K (Submodule.span K ({p.rep} : Set (ι → K))) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({p.rep} : Set (ι → K))
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hle
    omega
  · set p := Projectivization.mk K x hx
    have hp : p ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (by simpa [p, Projectivization.mulHeight_mk hx] using hB)
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
    refine ⟨Submodule.span K ({p.rep} : Set (ι → K)), Finset.mem_image_of_mem _ hp, ?_⟩
    rw [show x = (c⁻¹ : Kˣ) • p.rep by rw [← hc, inv_smul_smul], Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma approxProd_rpow_le_euclidApproxProd
    (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : Place K → ι → Module.Dual F (ι → F))
    (L' : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F))
    (hL'_inl : ∀ v : InfinitePlace K, L' v.1 = L (.inl v))
    (hL'_inr : ∀ v : FinitePlace K, L' v.1 = L (.inr v))
    {x : ι → K} (hx : x ≠ 0) :
    (approxProd Finset.univ Sfin w L' x) ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
      (Real.sqrt (Fintype.card ι)) ^ Fintype.card ι * euclidApproxProd K Sfin w L x := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  set m_nat : ℕ := Fintype.card ι
  set m : ℝ := (m_nat : ℝ)
  set C : ℝ := (Real.sqrt m) ^ m_nat
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  let y : ι → F := fun j ↦ algebraMap K F (x j)
  have hinf_cmp :
      (∏ v : InfinitePlace K,
          (∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) ^ v.mult) ^ (1 / d) ≤
        C * ∏ v : InfinitePlace K, ∏ i : ι,
          (w v.1 (L (.inl v) i y)) ^ ((v.mult : ℝ) / d) / normPlaceVec K (.inl v) x := by
    refine (finset_prod_rpow Finset.univ _
      (fun v _ ↦ pow_nonneg (NumberField.prod_div_iSup_nonneg _ _ _ x) _) (1 / d)).trans_le ?_
    have hC_prod : C = ∏ v : InfinitePlace K,
        ((Real.sqrt m) ^ ((v.mult : ℝ) / d)) ^ m_nat := by
      symm
      rw [Finset.prod_pow, prod_rpow_mult_div_finrank (Real.sqrt m) (Real.sqrt_nonneg _)]
    rw [hC_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun v _ ↦ Real.rpow_nonneg (pow_nonneg (NumberField.prod_div_iSup_nonneg _ _ _ x) _) _)
      fun v _ ↦ ?_
    have hsup_pos : 0 < ⨆ j, v (x j) :=
      lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj₀)
        (le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) j₀)
    have hvec_pos : 0 < normPlaceVec K (.inl v) x := normPlaceVec_pos K hx (.inl v)
    have hvec_le := normPlaceVec_inl_le_sqrt_card_rpow_mul_iSup_rpow K v x
    let fv : ι → ℝ := fun i ↦ w v.1 (L (.inl v) i y)
    have hfv_nn : ∀ i, 0 ≤ fv i := fun _ ↦ apply_nonneg _ _
    have hbase_eq :
        ((∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) ^ v.mult) ^ (1 / d) =
          ∏ i : ι, (fv i / ⨆ j, v (x j)) ^ ((v.mult : ℝ) / d) := by
      set P : ℝ := ∏ i : ι, fv i / ⨆ j, v (x j)
      have hP_eq : (∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) = P := by
        simp only [hL'_inl v, P, fv]
      have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ div_nonneg (hfv_nn i) hsup_pos.le
      calc ((∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) ^ v.mult) ^ (1 / d)
          = (P ^ v.mult) ^ (1 / d) := by rw [hP_eq]
        _ = P ^ ((v.mult : ℝ) / d) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_nn, mul_one_div]
        _ = ∏ i : ι, (fv i / ⨆ j, v (x j)) ^ ((v.mult : ℝ) / d) :=
            finset_prod_rpow Finset.univ _ (fun i _ ↦ div_nonneg (hfv_nn i) hsup_pos.le) _
    refine hbase_eq.trans_le ?_
    change (∏ i : ι, (fv i / ⨆ j, v (x j)) ^ ((v.mult : ℝ) / d)) ≤
      ((Real.sqrt m) ^ ((v.mult : ℝ) / d)) ^ Fintype.card ι *
        ∏ i : ι, fv i ^ ((v.mult : ℝ) / d) / normPlaceVec K (.inl v) x
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun i _ ↦ Real.rpow_nonneg (div_nonneg (hfv_nn i) hsup_pos.le) _) fun i _ ↦ ?_
    rw [Real.div_rpow (hfv_nn i) hsup_pos.le, mul_div_assoc',
      div_le_div_iff₀ (Real.rpow_pos_of_pos hsup_pos _) hvec_pos]
    calc fv i ^ ((v.mult : ℝ) / d) * normPlaceVec K (.inl v) x
        ≤ fv i ^ ((v.mult : ℝ) / d) *
            ((Real.sqrt m) ^ ((v.mult : ℝ) / d) * (⨆ j, v (x j)) ^ ((v.mult : ℝ) / d)) :=
          mul_le_mul_of_nonneg_left hvec_le (Real.rpow_nonneg (hfv_nn i) _)
      _ = (Real.sqrt m) ^ ((v.mult : ℝ) / d) * fv i ^ ((v.mult : ℝ) / d) *
            (⨆ j, v (x j)) ^ ((v.mult : ℝ) / d) := by ring
  have hfin_cmp :
      (∏ v ∈ Sfin, ∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) ^ (1 / d) =
        ∏ v ∈ Sfin, ∏ i : ι,
          (w v.1 (L (.inr v) i y)) ^ (1 / d) / normPlaceVec K (.inr v) x := by
    refine (finset_prod_rpow Sfin _
      (fun v _ ↦ NumberField.prod_div_iSup_nonneg _ _ _ x) (1 / d)).trans ?_
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hsup_pos : 0 < ⨆ j, v (x j) :=
      lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj₀)
        (le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) j₀)
    rw [hL'_inr v]
    refine (finset_prod_rpow Finset.univ _
      (fun i _ ↦ div_nonneg (apply_nonneg _ _) hsup_pos.le) (1 / d)).trans ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow (apply_nonneg _ _) hsup_pos.le, normPlaceVec_inr_eq_iSup_rpow]
  have hA_nn : 0 ≤ ∏ v : InfinitePlace K,
      (∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) ^ v.mult :=
    Finset.prod_nonneg fun v _ ↦ pow_nonneg (NumberField.prod_div_iSup_nonneg _ _ _ x) _
  have hB_nn : 0 ≤ ∏ v ∈ Sfin, ∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j) :=
    Finset.prod_nonneg fun v _ ↦ NumberField.prod_div_iSup_nonneg _ _ _ x
  calc (approxProd Finset.univ Sfin w L' x) ^ (1 / d)
      = (∏ v : InfinitePlace K,
          (∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) ^ v.mult) ^ (1 / d) *
        (∏ v ∈ Sfin, ∏ i : ι, w v.1 (L' v.1 i y) / ⨆ j, v (x j)) ^ (1 / d) := by
        rw [approxProd_def]
        exact Real.mul_rpow hA_nn hB_nn
    _ ≤ (C * ∏ v : InfinitePlace K, ∏ i : ι,
          (w v.1 (L (.inl v) i y)) ^ ((v.mult : ℝ) / d) / normPlaceVec K (.inl v) x) *
        (∏ v ∈ Sfin, ∏ i : ι,
          (w v.1 (L (.inr v) i y)) ^ (1 / d) / normPlaceVec K (.inr v) x) := by
        rw [← hfin_cmp]
        exact mul_le_mul_of_nonneg_right hinf_cmp (Real.rpow_nonneg hB_nn _)
    _ = C * euclidApproxProd K Sfin w L x := by
        rw [euclidApproxProd_def, mul_assoc]

/-- **Schlickewei–Schmidt Subspace Theorem for Euclidean multiplicative height**: let `K` be an
algebraic number field, `F / K` an algebraic extension, `ι` a finite index type with
`2 ≤ Fintype.card ι`, and `Sfin` a finite set of finite places of `K` (together with all infinite
places of `K`). Given extensions `w v.1` on `F` lying over `v.1` and `F`-linearly independent
families of linear forms `L (.inl v)` for all `v : InfinitePlace K` and `L (.inr v)` for all
`v ∈ Sfin`, for every `ε > 0` there exists a finite collection `T` of proper `K`-linear subspaces
of `K^ι` containing every nonzero `x : ι → K` satisfying
`euclidApproxProd K Sfin w L x ≤ euclidMulHeight x ^ (-(Fintype.card ι : ℝ) - ε)`. -/
theorem subspace_theorem_euclidHeight [Algebra.IsAlgebraic K F]
    (hι : 2 ≤ Fintype.card ι)
    (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : Place K → ι → Module.Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L (.inl v)))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L (.inr v)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        euclidApproxProd K Sfin w L x ≤ euclidMulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  let L' : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F) := fun u ↦
    if h : ∃ p : Place K, placeToAbsoluteValue p = u then L h.choose else 0
  have hL'_inl (v : InfinitePlace K) : L' v.1 = L (.inl v) := by
    have hex : ∃ p : Place K, placeToAbsoluteValue p = v.1 := ⟨.inl v, by simp⟩
    simp only [L', hex, dite_true]
    exact congrArg L (placeToAbsoluteValue_injective hex.choose_spec)
  have hL'_inr (v : FinitePlace K) : L' v.1 = L (.inr v) := by
    have hex : ∃ p : Place K, placeToAbsoluteValue p = v.1 := ⟨.inr v, by simp⟩
    simp only [L', hex, dite_true]
    exact congrArg L (placeToAbsoluteValue_injective hex.choose_spec)
  set d_nat : ℕ := Module.finrank ℚ K
  set d : ℝ := (d_nat : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set m_nat : ℕ := Fintype.card ι
  set m : ℝ := (m_nat : ℝ)
  have hm_ge2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hι
  set C : ℝ := (Real.sqrt m) ^ m_nat
  have hC_pos : 0 < C := pow_pos (Real.sqrt_pos.mpr (by linarith)) _
  set K_const : ℝ := C ^ d_nat
  have hK_pos : 0 < K_const := pow_pos hC_pos _
  set B : ℝ := K_const ^ (ε / 2)⁻¹
  obtain ⟨T_bdd, hT_bdd_prop, hT_bdd_cov⟩ :=
    exists_finset_proper_covering_mulHeight_le (K := K) hι B
  obtain ⟨T_schmidt, hT_schmidt_prop, hT_schmidt_cov⟩ :=
    NumberField.schmidt_subspace_theorem hι Finset.univ Sfin w
      (fun v _ ↦ hwInf v) hwFin L'
      (fun v _ ↦ hL'_inl v ▸ hLInf v)
      (fun v hv ↦ hL'_inr v ▸ hLFin v hv) (half_pos hε)
  refine ⟨T_bdd ∪ T_schmidt, fun W hW ↦ ?_, fun x hx happrox ↦ ?_⟩
  · rcases Finset.mem_union.mp hW with hB | hS
    · exact hT_bdd_prop W hB
    · exact hT_schmidt_prop W hS
  · by_cases hH_le : Height.mulHeight x ≤ B
    · obtain ⟨W, hWT, hxW⟩ := hT_bdd_cov x hx hH_le
      exact ⟨W, Finset.mem_union_left _ hWT, hxW⟩
    push Not at hH_le
    have happrox_rpow : (approxProd Finset.univ Sfin w L' x) ^ (1 / d) ≤
        C * euclidApproxProd K Sfin w L x :=
      approxProd_rpow_le_euclidApproxProd Sfin w L L' hL'_inl hL'_inr hx
    have hH_pos : 0 < Height.mulHeight x := Height.mulHeight_pos x
    have heuclid_rpow : euclidMulHeight x ^ (-m - ε) ≤
        Height.mulHeight x ^ ((-m - ε) / d) := by
      calc euclidMulHeight x ^ (-m - ε)
          ≤ (Height.mulHeight x ^ (1 / d)) ^ (-m - ε) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hH_pos _)
              (mulHeight_rpow_le_euclidMulHeight hx) (by linarith)
        _ = Height.mulHeight x ^ ((-m - ε) / d) := by
            rw [← Real.rpow_mul hH_pos.le, one_div_mul_eq_div]
    have happrox_le_K : approxProd Finset.univ Sfin w L' x ≤
        K_const * Height.mulHeight x ^ (-m - ε) := by
      have h1 : (approxProd Finset.univ Sfin w L' x) ^ (1 / d) ≤
          C * Height.mulHeight x ^ ((-m - ε) / d) :=
        happrox_rpow.trans (mul_le_mul_of_nonneg_left (happrox.trans heuclid_rpow) hC_pos.le)
      have h2 : ((approxProd Finset.univ Sfin w L' x) ^ (1 / d)) ^ d_nat ≤
          (C * Height.mulHeight x ^ ((-m - ε) / d)) ^ d_nat :=
        pow_le_pow_left₀ (Real.rpow_nonneg (approxProd_nonneg x) _) h1 d_nat
      rwa [← Real.rpow_mul_natCast (approxProd_nonneg x), one_div_mul_cancel hd_pos.ne',
        Real.rpow_one, mul_pow, ← Real.rpow_mul_natCast hH_pos.le,
        div_mul_cancel₀ _ hd_pos.ne'] at h2
    have hK_le : K_const ≤ Height.mulHeight x ^ (ε / 2) := by
      have hε2 : 0 < ε / 2 := half_pos hε
      calc K_const = B ^ (ε / 2) := by
            rw [← Real.rpow_mul hK_pos.le, inv_mul_cancel₀ hε2.ne', Real.rpow_one]
        _ ≤ Height.mulHeight x ^ (ε / 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) hH_le.le hε2.le
    have happrox_schmidt : approxProd Finset.univ Sfin w L' x ≤
        Height.mulHeight x ^ (-m - ε / 2) := by
      calc approxProd Finset.univ Sfin w L' x
          ≤ K_const * Height.mulHeight x ^ (-m - ε) := happrox_le_K
        _ ≤ Height.mulHeight x ^ (ε / 2) * Height.mulHeight x ^ (-m - ε) :=
            mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hH_pos.le _)
        _ = Height.mulHeight x ^ (-m - ε / 2) := by
            rw [← Real.rpow_add hH_pos]; congr 1; ring
    obtain ⟨W, hWT, hxW⟩ := hT_schmidt_cov x hx happrox_schmidt
    exact ⟨W, Finset.mem_union_right _ hWT, hxW⟩

end SubspaceTheorem

end Papers.arxiv_2604_12468
