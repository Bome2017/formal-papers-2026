module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva and James A. Sellers,
   "Arithmetic Properties Satisfied by a Recent Integer Partition Function of Dombos",
   arXiv:2606.17440, https://arxiv.org/abs/2606.17440. Original paper copyright (c) 2026
   Robson da Silva and James A. Sellers, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.QSeries.ThetaDissection
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import PaperLib.NumberTheory.ModularForms.PartitionCongruence
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Dombos Integer Partitions and Generating Function Identities

Combinatorial foundations and $q$-series generating function identities from Robson da Silva and
James A. Sellers (`arXiv:2606.17440`, Sections 1 and 2) for Dombos's restricted partition function
$dp(n)$, counting integer partitions of $n$ whose parts are divisible by $4$ or congruent to
$\pm 1 \pmod{6}$.

## Main declarations

* `Papers.arxiv_2606_17440.IsDombosPart`, `Papers.arxiv_2606_17440.isDombosPart_def`,
  `Papers.arxiv_2606_17440.isDombosPart_iff`,
  `Papers.arxiv_2606_17440.isDombosPart_iff_int_modEq`,
  `Papers.arxiv_2606_17440.instDecidablePredIsDombosPart`,
  `Papers.arxiv_2606_17440.isDombosPart_one`, `Papers.arxiv_2606_17440.isDombosPart_four`,
  `Papers.arxiv_2606_17440.isDombosPart_five`,
  `Papers.arxiv_2606_17440.not_isDombosPart_two`,
  `Papers.arxiv_2606_17440.not_isDombosPart_three`,
  `Papers.arxiv_2606_17440.not_isDombosPart_six`.
* `Papers.arxiv_2606_17440.dombosPartitions`, `Papers.arxiv_2606_17440.dombosPartitions_def`,
  `Papers.arxiv_2606_17440.mem_dombosPartitions_iff`,
  `Papers.arxiv_2606_17440.dombosPartitionCount`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_def`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_le_card_partition`.
* `Papers.arxiv_2606_17440.dombosPartitionSeries`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_def`,
  `Papers.arxiv_2606_17440.coeff_dombosPartitionSeries`,
  `Papers.arxiv_2606_17440.constantCoeff_dombosPartitionSeries`,
  `Papers.arxiv_2606_17440.map_dombosPartitionSeries`,
  `Papers.arxiv_2606_17440.isUnit_dombosPartitionSeries`.
* `Papers.arxiv_2606_17440.ramanujan_partition_congruences`: Ramanujan's congruences for $p(n)$
  modulo $5$, $7$, and $11$.
* `Papers.arxiv_2606_17440.hasProd_dombosPartitionSeries`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_eq_tprod_restricted`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_mul_tprod_gf1`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_eq_invOfUnit_gf1`,
  `Papers.arxiv_2606_17440.summable_norm_dombosPartitionCount_mul_pow`,
  `Papers.arxiv_2606_17440.summable_dombosPartitionCount_mul_pow`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_analytic_gf1`.
* `Papers.arxiv_2606_17440.tprod_dombos_mod_six_mul`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_mul_gf2`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_eq_gf2`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_analytic_gf2`.
* `Papers.arxiv_2606_17440.dombosPartitionCount_zero`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_one`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_two`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_three`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_four`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_seven`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_ten`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_sixteen`.

## Source correspondence

Source file:
`DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex`
(Sections 1–2, lines 71–287; commented-out `eq3`, `eq4`, `eq8`, `eq9`, and `Euler` are inactive):

* **Section 1, unlabelled Theorem 1.1** (lines 77–84):
  `Papers.arxiv_2606_17440.ramanujan_partition_congruences`
  (`Nat.Partition.card_partition_five_mul_add_four_modEq_zero`,
  `Nat.Partition.card_partition_seven_mul_add_five_modEq_zero`,
  `Nat.Partition.card_partition_eleven_mul_add_six_modEq_zero` in
  `PaperLib.NumberTheory.ModularForms.PartitionCongruence`).
* **Section 1, Dombos partitions and $dp(n)$** (lines 87–88):
  `Papers.arxiv_2606_17440.IsDombosPart`,
  `Papers.arxiv_2606_17440.isDombosPart_iff_int_modEq`,
  `Papers.arxiv_2606_17440.dombosPartitions`,
  `Papers.arxiv_2606_17440.dombosPartitionCount`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries`.
* **Section 1, Equation `\eqref{gf1}`** (lines 88–93):
  `Papers.arxiv_2606_17440.hasProd_dombosPartitionSeries`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_eq_tprod_restricted`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_mul_tprod_gf1`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_eq_invOfUnit_gf1`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_analytic_gf1`.
* **Section 2, Lemma 2.1 / `\eqref{gf2}`** (lines 156–183):
  `Papers.arxiv_2606_17440.tprod_dombos_mod_six_mul`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_mul_gf2`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_eq_gf2`,
  `Papers.arxiv_2606_17440.dombosPartitionSeries_analytic_gf2`.
* **Section 2, Preliminary dissections and theta identities** (lines 185–282, in
  `PaperLib.NumberTheory.QSeries` modules `RamanujanTheta`, `TwoDissection`, `ThetaDissection`,
  `ThetaCubicDissection`, and `ThetaAsymptotics`):
  - `\eqref{eq1061}`: `PowerSeries.pentagonalSeries_sq_two_dissect`,
    `PowerSeries.pentagonalSeries_sq_eq_invOfUnit_two_dissect`.
  - `\eqref{eq2}`: `PowerSeries.invOfUnit_pentagonalSeries_sq_two_dissect_cleared`,
    `PowerSeries.invOfUnit_pentagonalSeries_sq_two_dissect`.
  - `\eqref{eq5}`: `PowerSeries.expand_two_mul_inv_pentagonalSeries_expand_four_cleared`,
    `PowerSeries.expand_two_mul_inv_pentagonalSeries_expand_four_three_dissect`.
  - `\eqref{eq6}`: `PowerSeries.expand_two_mul_inv_pentagonalSeries_sq_cleared`,
    `PowerSeries.expand_two_mul_inv_pentagonalSeries_sq_three_dissect`.
  - `\eqref{eq7}`: `PowerSeries.pentagonalSeries_sq_mul_expand_three_dissect`,
    `PowerSeries.rescale_neg_one_ramanujanPhi_eq_invOfUnit`,
    `PowerSeries.ramanujanPhi_rescale_neg_one_eq_mul_invOfUnit`.
  - `\eqref{eq1062}`: `PowerSeries.expand_two_cube_mul_inv_pentagonalSeries_cube_cleared`,
    `PowerSeries.expand_two_cube_mul_inv_pentagonalSeries_cube_three_dissect`.
  - Ramanujan's $\phi(q), \psi(q)$ (lines 255–260): `PowerSeries.ramanujanPhi`,
    `PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq`,
    `PowerSeries.ramanujanPsi`, `PowerSeries.pentagonalSeries_mul_ramanujanPsi`,
    `PowerSeries.ramanujanPsi_eq_expand_two_sq_mul_invOfUnit`.
  - `\eqref{3diss1/psi}`: `PowerSeries.invOfUnit_ramanujanPsi_three_dissect_cleared`,
    `PowerSeries.invOfUnit_ramanujanPsi_three_dissect`,
    `PowerSeries.pentagonalSeries_mul_inv_expand_two_sq_three_dissect`.
  - `\eqref{Jacobi}`: `PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries`,
    `PowerSeries.jacobiCubeSeries_eq_tsum`,
    `QSeries.tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_17440

open Nat.Partition PowerSeries
open scoped Finset PowerSeries PowerSeries.WithPiTopology Topology

/-! ### 1. Dombos Partitions, Counts, and Generating Series -/

/-- A natural number `k` is an admissible Dombos part if `4 ∣ k` or `k ≡ ±1 (mod 6)`. -/
def IsDombosPart (k : ℕ) : Prop := 4 ∣ k ∨ k % 6 = 1 ∨ k % 6 = 5

/-- Definitional unfolding of `Papers.arxiv_2606_17440.IsDombosPart`. -/
theorem isDombosPart_def (k : ℕ) : IsDombosPart k = (4 ∣ k ∨ k % 6 = 1 ∨ k % 6 = 5) := rfl

/-- Characterization of `Papers.arxiv_2606_17440.IsDombosPart` via divisibility by `4` or
residue mod `6`. -/
@[simp, grind =]
theorem isDombosPart_iff {k : ℕ} : IsDombosPart k ↔ 4 ∣ k ∨ k % 6 = 1 ∨ k % 6 = 5 := Iff.rfl

/-- Decidability of `Papers.arxiv_2606_17440.IsDombosPart`. -/
instance instDecidablePredIsDombosPart : DecidablePred IsDombosPart :=
  fun k ↦ inferInstanceAs (Decidable (4 ∣ k ∨ k % 6 = 1 ∨ k % 6 = 5))

/-- Equivalence of `Papers.arxiv_2606_17440.IsDombosPart k` with
`4 ∣ k ∨ k ≡ ±1 (mod 6)` over `ℤ`. -/
theorem isDombosPart_iff_int_modEq (k : ℕ) :
    IsDombosPart k ↔ 4 ∣ k ∨ (k : ℤ) ≡ 1 [ZMOD 6] ∨ (k : ℤ) ≡ -1 [ZMOD 6] := by
  rw [isDombosPart_iff, Int.ModEq, Int.ModEq]; omega

/-- Part `1` is an admissible Dombos part (`1 ≡ 1 (mod 6)`). -/
theorem isDombosPart_one : IsDombosPart 1 := by decide

/-- Part `4` is an admissible Dombos part (`4 ∣ 4`). -/
theorem isDombosPart_four : IsDombosPart 4 := by decide

/-- Part `5` is an admissible Dombos part (`5 ≡ -1 (mod 6)`). -/
theorem isDombosPart_five : IsDombosPart 5 := by decide

/-- Part `2` is not an admissible Dombos part. -/
theorem not_isDombosPart_two : ¬ IsDombosPart 2 := by decide

/-- Part `3` is not an admissible Dombos part. -/
theorem not_isDombosPart_three : ¬ IsDombosPart 3 := by decide

/-- Part `6` is not an admissible Dombos part. -/
theorem not_isDombosPart_six : ¬ IsDombosPart 6 := by decide

/-- Finite set of Dombos partitions of `n`, whose parts all satisfy `Nat.Partition.IsDombosPart`. -/
def dombosPartitions (n : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n IsDombosPart

/-- Definitional unfolding of `Nat.Partition.dombosPartitions`. -/
theorem dombosPartitions_def (n : ℕ) :
    dombosPartitions n = Nat.Partition.restricted n IsDombosPart := rfl

/-- Membership characterization for `Nat.Partition.dombosPartitions`. -/
@[simp, grind =]
theorem mem_dombosPartitions_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ dombosPartitions n ↔ ∀ x ∈ p.parts, IsDombosPart x := by
  simp [dombosPartitions_def, Nat.Partition.restricted]

/-- Dombos's partition function $dp(n)$, counting partitions of `n` into Dombos parts. -/
def dombosPartitionCount (n : ℕ) : ℕ := #(dombosPartitions n)

/-- Definitional unfolding of `Nat.Partition.dombosPartitionCount`. -/
theorem dombosPartitionCount_def (n : ℕ) : dombosPartitionCount n = #(dombosPartitions n) := rfl

/-- Upper bound $dp(n) \le p(n)$ comparing Dombos partitions with unrestricted partitions of `n`. -/
theorem dombosPartitionCount_le_card_partition (n : ℕ) :
    dombosPartitionCount n ≤ Fintype.card (Nat.Partition n) := by
  simpa only [dombosPartitionCount_def] using Finset.card_le_univ (dombosPartitions n)

/-- There is `1` Dombos partition of `0` (the empty partition). -/
@[simp, grind =]
theorem dombosPartitionCount_zero : dombosPartitionCount 0 = 1 := by
  have huniv : dombosPartitions 0 = Finset.univ := by
    ext p
    simp only [mem_dombosPartitions_iff, Finset.mem_univ, iff_true, partition_zero_parts,
      Multiset.notMem_zero, IsEmpty.forall_iff]
    intro _
    trivial
  rw [dombosPartitionCount_def, huniv, Finset.card_univ, Fintype.card_unique]

/-- There is `1` Dombos partition of `1` (the single part `1`). -/
@[simp, grind =]
theorem dombosPartitionCount_one : dombosPartitionCount 1 = 1 := by
  have huniv : dombosPartitions 1 = Finset.univ := by
    ext p
    simp only [mem_dombosPartitions_iff, Finset.mem_univ, iff_true, partition_one_parts,
      Multiset.mem_singleton]
    rintro _ rfl
    exact isDombosPart_one
  rw [dombosPartitionCount_def, huniv, Finset.card_univ, Fintype.card_unique]

/-- Formal generating series $\sum_{n=0}^\infty dp(n) X^n \in R\llbracket X \rrbracket$ of Dombos's
partition function over a semiring `R`. -/
noncomputable def dombosPartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (dombosPartitionCount n : R)

/-- Definitional unfolding of `Nat.Partition.dombosPartitionSeries`. -/
theorem dombosPartitionSeries_def (R : Type*) [Semiring R] :
    dombosPartitionSeries R = PowerSeries.mk fun n ↦ (dombosPartitionCount n : R) := rfl

/-- Coefficient extraction for `Nat.Partition.dombosPartitionSeries`. -/
@[simp, grind =]
theorem coeff_dombosPartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (dombosPartitionSeries R).coeff n = (dombosPartitionCount n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `dombosPartitionSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_dombosPartitionSeries (R : Type*) [Semiring R] :
    (dombosPartitionSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dombosPartitionSeries,
    dombosPartitionCount_zero, Nat.cast_one]

/-- Semiring homomorphisms map `dombosPartitionSeries R` to `dombosPartitionSeries S`. -/
@[simp]
theorem map_dombosPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (dombosPartitionSeries R) = dombosPartitionSeries S := by
  ext n; simp

/-- Over any commutative ring `R`, `dombosPartitionSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_dombosPartitionSeries (R : Type*) [CommRing R] :
    IsUnit (dombosPartitionSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_dombosPartitionSeries]; exact isUnit_one

/-! ### 2. Ramanujan's Congruences for $p(n)$ -/

/-- Ramanujan's classical congruences for $p(n)$ modulo $5$, $7$, and $11$. -/
theorem ramanujan_partition_congruences (n : ℕ) :
    Fintype.card (Nat.Partition (5 * n + 4)) ≡ 0 [MOD 5] ∧
      Fintype.card (Nat.Partition (7 * n + 5)) ≡ 0 [MOD 7] ∧
      Fintype.card (Nat.Partition (11 * n + 6)) ≡ 0 [MOD 11] :=
  ⟨card_partition_five_mul_add_four_modEq_zero n,
   card_partition_seven_mul_add_five_modEq_zero n,
   card_partition_eleven_mul_add_six_modEq_zero n⟩

/-! ### 3. Formal Generating Function (`gf1`) and Quotient Identity (`gf2`) -/

section FormalProductSemiring
variable (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R]

/-- Infinite-product convergence for `dombosPartitionSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_dombosPartitionSeries :
    HasProd (fun i : ℕ ↦ if IsDombosPart (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (dombosPartitionSeries R) :=
  hasProd_powerSeriesMk_card_restricted R IsDombosPart

/-- Infinite-product representation of `dombosPartitionSeries R` over a Hausdorff topological
commutative semiring `R`. -/
theorem dombosPartitionSeries_eq_tprod_restricted :
    dombosPartitionSeries R =
      ∏' i : ℕ, if IsDombosPart (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1 :=
  (hasProd_dombosPartitionSeries R).tprod_eq.symm

end FormalProductSemiring

section FormalProductsRing

private lemma dvd_one_sub_X_pow_linear {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (c * i + b)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩

private lemma dombosFactor_dvd {R : Type*} [CommRing R] :
    ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣
        (if IsDombosPart (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    split_ifs
    · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))
    · simp⟩

private lemma dombosFactor_pos {R : Type*} [CommRing R] [TopologicalSpace R] (r : ℕ)
    (hr : ∀ m : ℕ, IsDombosPart (12 * m + r + 1)) :
    (∏' m : ℕ, if IsDombosPart (12 * m + r + 1) then
        1 - (X : R⟦X⟧) ^ (12 * m + r + 1) else 1) =
      ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + (r + 1))) :=
  tprod_congr fun m ↦ by
    split_ifs with h
    · rw [Nat.add_assoc]
    · exact absurd (hr m) h

private lemma dombosFactor_neg {R : Type*} [CommRing R] [TopologicalSpace R] (r : ℕ)
    (hr : ∀ m : ℕ, ¬ IsDombosPart (12 * m + r + 1)) :
    (∏' m : ℕ, if IsDombosPart (12 * m + r + 1) then
        1 - (X : R⟦X⟧) ^ (12 * m + r + 1) else 1) = 1 := by
  have h1 : (fun m : ℕ ↦ if IsDombosPart (12 * m + r + 1) then
      1 - (X : R⟦X⟧) ^ (12 * m + r + 1) else 1) = fun _ ↦ (1 : R⟦X⟧) :=
    funext fun m ↦ by
      split_ifs with h
      · exact absurd h (hr m)
      · rfl
  rw [h1, tprod_one]

private lemma tprod_dombosFactor_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' i : ℕ, if IsDombosPart (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1) =
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 12)
    (g := fun i : ℕ ↦ if IsDombosPart (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)
    dombosFactor_dvd
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hsplit
  rw [dombosFactor_pos 0 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_neg 1 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_neg 2 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_pos 3 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_pos 4 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_neg 5 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_pos 6 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_pos 7 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_neg 8 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_neg 9 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_pos 10 (fun m ↦ by rw [isDombosPart_iff]; omega),
    dombosFactor_pos 11 (fun m ↦ by rw [isDombosPart_iff]; omega)] at hsplit
  simp only [mul_one] at hsplit
  have h6_1 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) =
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 1))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 7))) := by
    have h2 := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2)
      (g := fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (6 * n + 1)) (dvd_one_sub_X_pow_linear (NeZero.ne 6) 1)
    rw [Finset.prod_range_succ, Finset.prod_range_one] at h2
    exact h2.trans (congrArg₂ (· * ·)
      (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega))
      (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega)))
  have h6_5 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) =
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 5))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 11))) := by
    have h2 := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2)
      (g := fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (6 * n + 5)) (dvd_one_sub_X_pow_linear (NeZero.ne 6) 5)
    rw [Finset.prod_range_succ, Finset.prod_range_one] at h2
    exact h2.trans (congrArg₂ (· * ·)
      (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega))
      (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega)))
  have h4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 4))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 8))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 12))) := by
    rw [expand_pentagonalSeries_eq_tprod]
    have h3 := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
      (g := fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (4 * (n + 1)))
      (by simpa only [Nat.mul_add, mul_one] using dvd_one_sub_X_pow_linear (R := R) (NeZero.ne 4) 4)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h3
    exact h3.trans (congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega))
        (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega)))
      (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega)))
  rw [hsplit, h6_1, h6_5, h4]
  set p1 : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 1))
  set p4 : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 4))
  set p5 : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 5))
  set p7 : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 7))
  set p8 : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 8))
  set p11 : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 11))
  set p12 : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (12 * m + 12))
  ring

private lemma tprod_six_mul_add_eq_mk {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (b : ℕ) :
    (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + b))) =
      PowerSeries.mk fun n ↦
        PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), (1 - (X : R⟦X⟧) ^ (6 * i + b))) := by
  have h := (PowerSeries.hasProd_one_sub_mul_pow ((X : R⟦X⟧) ^ b) (q := (X : R⟦X⟧) ^ 6)
    (by simp)).tprod_eq
  have hfun : (fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ b * ((X : R⟦X⟧) ^ 6) ^ m) =
      fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (6 * m + b) :=
    funext fun m ↦ by rw [← pow_mul, ← pow_add, add_comm]
  rwa [hfun] at h

/-- Denominator-cleared formal generating function identity
$G(X) (X; X^6)_\infty (X^5; X^6)_\infty (X^4; X^4)_\infty = 1$ in `PowerSeries.WithPiTopology` over
any commutative ring `R` equipped with a Hausdorff topology. -/
theorem dombosPartitionSeries_mul_tprod_gf1 (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    dombosPartitionSeries R *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) = 1 := by
  rw [tprod_six_mul_add_eq_mk 1, tprod_six_mul_add_eq_mk 5]
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [← tprod_six_mul_add_eq_mk 1, ← tprod_six_mul_add_eq_mk 5]
  let g : ℕ → R⟦X⟧ := fun i ↦ if IsDombosPart (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1
  have hg : HasProd g (∏' i : ℕ, g i) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      dsimp only [g]; split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))
      · simp).multipliable.hasProd
  have hmul := (hasProd_dombosPartitionSeries R).mul hg
  have hpair : (fun i : ℕ ↦
      (if IsDombosPart (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) * g i) =
      fun _ ↦ (1 : R⟦X⟧) := funext fun i ↦ by
    dsimp only [g]; split_ifs
    · simp_rw [pow_mul]
      exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · simp
  rw [hpair] at hmul
  have heq := hmul.unique hasProd_one
  dsimp only [g] at heq
  rw [tprod_dombosFactor_eq] at heq
  simpa only [mul_assoc] using heq

/-- Unit-inverse formal generating function identity
$G(X) = ((X; X^6)_\infty (X^5; X^6)_\infty (X^4; X^4)_\infty)^{-1}$ in `R⟦X⟧` over any commutative
ring `R` equipped with a Hausdorff topology. -/
theorem dombosPartitionSeries_eq_invOfUnit_gf1 (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    dombosPartitionSeries R =
      invOfUnit
        ((∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
          (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 := by
  have hc1 : constantCoeff (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) = 1 := by
    have hf : (fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (6 * m + 1)) = fun m ↦ 1 - X * ((X : R⟦X⟧) ^ 6) ^ m :=
      funext fun m ↦ by rw [← pow_mul, pow_add, pow_one, mul_comm (X ^ (6 * m))]
    rw [hf, constantCoeff_tprod_one_sub_mul_pow X (by simp)]; simp
  have hc5 : constantCoeff (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) = 1 := by
    have hf : (fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (6 * m + 5)) =
        fun m ↦ 1 - X ^ 5 * ((X : R⟦X⟧) ^ 6) ^ m :=
      funext fun m ↦ by rw [← pow_mul, ← pow_add, add_comm]
    rw [hf, constantCoeff_tprod_one_sub_mul_pow (X ^ 5) (by simp)]; simp
  have hcc : constantCoeff
      ((∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R)) = 1 := by
    rw [map_mul, map_mul, hc1, hc5, constantCoeff_expand_pentagonalSeries 4 (NeZero.ne 4),
      mul_one, mul_one]
  have heq := (eq_mul_invOfUnit_iff hcc).mpr
    (by simpa only [mul_assoc] using dombosPartitionSeries_mul_tprod_gf1 R)
  rwa [one_mul] at heq

/-- Mod-$6$ infinite-product identity $(X; X^6)_\infty (X^5; X^6)_\infty f_2 f_3 = f_1 f_6$ in
`R⟦X⟧` over any commutative ring `R` equipped with a Hausdorff topology. -/
theorem tprod_dombos_mod_six_mul (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
  have hm_odd : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))).multipliable
  have h3 := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_mul_expand_two (R := R))
  rw [map_mul, ← expand_mul, expand_tprod hm_odd] at h3
  have h3e : expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 3))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    rw [show expand 6 (NeZero.ne 6) (pentagonalSeries R) =
        expand (3 * 2) (NeZero.ne 6) (pentagonalSeries R) from rfl,
      show (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ (6 * m + 3))) =
        fun m : ℕ ↦ expand 3 (NeZero.ne 3) (1 - (X : R⟦X⟧) ^ (2 * m + 1)) from funext fun m ↦ by
          rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega]
    exact h3.symm
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun k : ℕ ↦ 1 - (X : R⟦X⟧) ^ (2 * k + 1)) (dvd_one_sub_X_pow_linear (NeZero.ne 2) 1)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hsplit' : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1))) =
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 3))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) :=
    hsplit.trans (congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega))
        (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega)))
      (tprod_congr fun m ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega)))
  calc (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R)
      = ((∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))) *
          (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 3))) *
          (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) := by rw [h3e]; ring
    _ = pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
        rw [← hsplit', tprod_one_sub_odd_mul_expand_two]

/-- Characteristic-free denominator-cleared generating function identity
$G(X) f_1 f_4 f_6 = f_2 f_3$ in `R⟦X⟧` over every commutative ring `R`. -/
theorem dombosPartitionSeries_mul_gf2 (R : Type*) [CommRing R] :
    dombosPartitionSeries R * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  set P₁ : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 1))
  set P₅ : R⟦X⟧ := ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (6 * m + 5))
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₃ : R⟦X⟧ := expand 3 (NeZero.ne 3) f₁
  set f₄ : R⟦X⟧ := expand 4 (NeZero.ne 4) f₁
  set f₆ : R⟦X⟧ := expand 6 (NeZero.ne 6) f₁
  calc dombosPartitionSeries R * f₁ * f₄ * f₆
      = dombosPartitionSeries R * (f₁ * f₆) * f₄ := by ring
    _ = dombosPartitionSeries R * (P₁ * P₅ * f₂ * f₃) * f₄ := by rw [← tprod_dombos_mod_six_mul R]
    _ = (dombosPartitionSeries R * P₁ * P₅ * f₄) * (f₂ * f₃) := by ring
    _ = f₂ * f₃ := by rw [dombosPartitionSeries_mul_tprod_gf1 R, one_mul]

/-- Characteristic-free unit-inverse generating function identity
$G(X) = f_2 f_3 f_1^{-1} f_4^{-1} f_6^{-1}$ in `R⟦X⟧` over every commutative ring `R`. -/
theorem dombosPartitionSeries_eq_gf2 (R : Type*) [CommRing R] :
    dombosPartitionSeries R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 *
        invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 := by
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₃ : R⟦X⟧ := expand 3 (NeZero.ne 3) f₁
  set f₄ : R⟦X⟧ := expand 4 (NeZero.ne 4) f₁
  set f₆ : R⟦X⟧ := expand 6 (NeZero.ne 6) f₁
  have u1 : f₁ * invOfUnit f₁ 1 = 1 := mul_invOfUnit _ 1 (constantCoeff_pentagonalSeries R)
  have u4 : f₄ * invOfUnit f₄ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 4 (NeZero.ne 4))
  have u6 : f₆ * invOfUnit f₆ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 6 (NeZero.ne 6))
  have h := congrArg (· * (invOfUnit f₁ 1 * invOfUnit f₄ 1 * invOfUnit f₆ 1))
    (dombosPartitionSeries_mul_gf2 R)
  calc dombosPartitionSeries R
      = dombosPartitionSeries R * (f₁ * invOfUnit f₁ 1) *
          (f₄ * invOfUnit f₄ 1) * (f₆ * invOfUnit f₆ 1) := by rw [u1, u4, u6]; ring
    _ = dombosPartitionSeries R * f₁ * f₄ * f₆ *
          (invOfUnit f₁ 1 * invOfUnit f₄ 1 * invOfUnit f₆ 1) := by ring
    _ = f₂ * f₃ * (invOfUnit f₁ 1 * invOfUnit f₄ 1 * invOfUnit f₆ 1) := h
    _ = f₂ * f₃ * invOfUnit f₁ 1 * invOfUnit f₄ 1 * invOfUnit f₆ 1 := by ring

end FormalProductsRing

/-! ### 4. Analytic Unit-Disk Convergence and Generating Function Identities -/

section AnalyticUnitDisk

private lemma norm_natCast_le_real (𝕜 : Type*) [NormedField 𝕜] : ∀ n : ℕ, ‖(n : 𝕜)‖ ≤ (n : ℝ)
  | 0 => by simp
  | n + 1 => by
    push_cast
    exact (norm_add_le (n : 𝕜) 1).trans
      (by linarith [norm_natCast_le_real 𝕜 n, norm_one (α := 𝕜)])

private lemma coeff_le_coeff_pow_succ {f : PowerSeries ℕ} (hf : f.constantCoeff = 1)
    (k n : ℕ) : f.coeff n ≤ (f ^ (k + 1)).coeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have h0 : f.coeff 0 = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [pow_succ f (k + 1), PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    calc (f ^ (k + 1)).coeff n
        = (f ^ (k + 1)).coeff n * f.coeff (n - n) := by rw [Nat.sub_self, h0, mul_one]
      _ ≤ ∑ j ∈ Finset.range (n + 1), (f ^ (k + 1)).coeff j * f.coeff (n - j) :=
          Finset.single_le_sum (f := fun j ↦ (f ^ (k + 1)).coeff j * f.coeff (n - j))
            (fun _ _ ↦ Nat.zero_le _) hmem

private lemma dombosPartitionCount_le_yauZaslowNat (n : ℕ) :
    dombosPartitionCount n ≤ ModularForm.yauZaslowNat n := by
  have hyz : ModularForm.yauZaslowSeriesComplex = partitionSeries ℂ ^ 24 := by
    have h1 := ModularForm.shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex
    rw [ModularForm.shiftedDiscriminantPowerSeries_eq_pentagonalSeries_pow] at h1
    have h2 : pentagonalSeries ℂ ^ 24 * partitionSeries ℂ ^ 24 = 1 := by
      rw [← mul_pow, pentagonalSeries_mul_partitionSeries, one_pow]
    exact ((isUnit_pentagonalSeries ℂ).pow 24).mul_left_cancel (h1.trans h2.symm)
  have hmap : PowerSeries.map (Nat.castRingHom ℂ) (partitionSeries ℕ ^ 24) =
      partitionSeries ℂ ^ 24 := by rw [map_pow, map_partitionSeries]
  have hc := congrArg (PowerSeries.coeff n) (hmap.trans hyz.symm)
  rw [PowerSeries.coeff_map, Nat.coe_castRingHom, ModularForm.coeff_yauZaslowSeriesComplex,
    ← ModularForm.coe_yauZaslowNat_complex] at hc
  calc dombosPartitionCount n
      ≤ Fintype.card (Nat.Partition n) := dombosPartitionCount_le_card_partition n
    _ = (partitionSeries ℕ).coeff n := (coeff_partitionSeries ℕ n).symm
    _ ≤ (partitionSeries ℕ ^ 24).coeff n :=
        coeff_le_coeff_pow_succ (constantCoeff_partitionSeries ℕ) 23 n
    _ = ModularForm.yauZaslowNat n := Nat.cast_injective hc

private lemma summable_real_yauZaslowNat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (ModularForm.yauZaslowNat n : ℝ) * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact (hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]).summable
  · set y : ℝ := -Real.log r / (2 * Real.pi)
    have hy : 0 < y := _root_.div_pos (neg_pos.mpr (Real.log_neg hr_pos hr1))
      (mul_pos (two_pos : (0 : ℝ) < 2) Real.pi_pos)
    let τ : UpperHalfPlane := ⟨Complex.I * (y : ℂ), by simp [hy]⟩
    have hq_param : Function.Periodic.qParam 1 (τ : ℂ) = (r : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) / (1 : ℝ) =
          (Real.log r : ℂ) := by
        dsimp only [y]; push_cast
        calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (-(Real.log r : ℂ) / (2 * Real.pi))) / 1
            = (Complex.I * Complex.I) *
                ((2 * (Real.pi : ℂ)) * (-(Real.log r : ℂ) / (2 * Real.pi))) := by ring
          _ = -1 * (-(Real.log r : ℂ)) := by
              rw [Complex.I_mul_I]; congr 1; field_simp [hpi]
          _ = (Real.log r : ℂ) := by ring
      rw [Function.Periodic.qParam, show (τ : ℂ) = Complex.I * (y : ℂ) from rfl, hexp_arg,
        ← Complex.ofReal_exp, Real.exp_log hr_pos]
    have hsum := (ModularForm.hasSum_tprod_inv_eta_yauZaslow τ).summable.norm
    rw [hq_param] at hsum
    exact hsum.congr fun n ↦ by
      rw [← ModularForm.coe_yauZaslowNat_complex, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_of_nonneg hr0]

/-- Absolute summability of $\sum_{n=0}^\infty dp(n) q^n$ on $\lVert q \rVert < 1$ in any normed
field `𝕜`. -/
theorem summable_norm_dombosPartitionCount_mul_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(dombosPartitionCount n : 𝕜) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_real_yauZaslowNat_mul_pow (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  have hle : (dombosPartitionCount n : ℝ) ≤ (ModularForm.yauZaslowNat n : ℝ) := by
    exact_mod_cast dombosPartitionCount_le_yauZaslowNat n
  exact mul_le_mul_of_nonneg_right ((norm_natCast_le_real 𝕜 _).trans hle)
    (pow_nonneg (norm_nonneg q) n)

/-- Summability of $\sum_{n=0}^\infty dp(n) q^n$ on $\lVert q \rVert < 1$ in any complete normed
field `𝕜`. -/
theorem summable_dombosPartitionCount_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (dombosPartitionCount n : 𝕜) * q ^ n :=
  (summable_norm_dombosPartitionCount_mul_pow hq).of_norm

private lemma eval_intSeries_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {F G : PowerSeries ℤ} {q : 𝕜}
    (hF : Summable fun n : ℕ ↦ ‖((F.coeff n : ℤ) : 𝕜) * q ^ n‖)
    (hG : Summable fun n : ℕ ↦ ‖((G.coeff n : ℤ) : 𝕜) * q ^ n‖) :
    (Summable fun n : ℕ ↦ ‖(((F * G).coeff n : ℤ) : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, (((F * G).coeff n : ℤ) : 𝕜) * q ^ n) =
        (∑' n : ℕ, ((F.coeff n : ℤ) : 𝕜) * q ^ n) *
          (∑' n : ℕ, ((G.coeff n : ℤ) : 𝕜) * q ^ n) := by
  have hconv : ∀ n : ℕ, (((F * G).coeff n : ℤ) : 𝕜) * q ^ n =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        (((F.coeff ab.1 : ℤ) : 𝕜) * q ^ ab.1) * (((G.coeff ab.2 : ℤ) : 𝕜) * q ^ ab.2) := fun n ↦ by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [Int.cast_mul, ← hab', pow_add]; ring
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG).congr
    fun n ↦ by rw [hconv n], ?_⟩
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
  exact tsum_congr fun n ↦ hconv n

private lemma norm_coeff_pentagonal_int_le_one {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) :
    ‖(((pentagonalSeries ℤ).coeff m : ℤ) : 𝕜)‖ ≤ 1 := by
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow, Int.cast_neg,
      Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
  · rw [coeff_pentagonalSeries_eq_zero ℤ hm, Int.cast_zero, norm_zero]; exact zero_le_one

private lemma eval_pentagonalSeries_int {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {w : 𝕜}
    (hw : ‖w‖ < 1) :
    (Summable fun m : ℕ ↦ ‖(((pentagonalSeries ℤ).coeff m : ℤ) : 𝕜) * w ^ m‖) ∧
      (∑' m : ℕ, (((pentagonalSeries ℤ).coeff m : ℤ) : 𝕜) * w ^ m) =
        TauCeti.qPochhammerInf w w := by
  have hs : Summable fun m : ℕ ↦ ‖(((pentagonalSeries ℤ).coeff m : ℤ) : 𝕜) * w ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg w) hw)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) m) (norm_coeff_pentagonal_int_le_one m)
  refine ⟨hs, ?_⟩
  have h0 : ∀ m : ℕ, m ∉ Set.range pentagonal →
      (((pentagonalSeries ℤ).coeff m : ℤ) : 𝕜) * w ^ m = 0 := fun m hm ↦ by
    rw [coeff_pentagonalSeries_eq_zero ℤ hm, Int.cast_zero, zero_mul]
  have hrew := ((pentagonal_injective.hasSum_iff h0).mpr hs.of_norm.hasSum).tsum_eq
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hw, ← hrew]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  have hexp : (k * (3 * k - 1) / 2 : ℤ) = (pentagonal k : ℤ) := (natCast_pentagonal k).symm
  have hsign : (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ k.natAbs := by
    cases k with
    | ofNat m => simp
    | negSucc m =>
      have hna : (Int.negSucc m).natAbs = m + 1 := rfl
      rw [hna, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hsign, hexp, zpow_natCast]

private lemma eval_expand_pentagonalSeries_int {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {k : ℕ} (hk : k ≠ 0) {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖(((expand k hk (pentagonalSeries ℤ)).coeff n : ℤ) : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, (((expand k hk (pentagonalSeries ℤ)).coeff n : ℤ) : 𝕜) * q ^ n) =
        TauCeti.qPochhammerInf (q ^ k) (q ^ k) := by
  have hs : Summable fun n : ℕ ↦
      ‖(((expand k hk (pentagonalSeries ℤ)).coeff n : ℤ) : 𝕜) * q ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    rw [norm_mul, norm_pow]
    have hc : ‖(((expand k hk (pentagonalSeries ℤ)).coeff n : ℤ) : 𝕜)‖ ≤ 1 := by
      by_cases hd : k ∣ n
      · obtain ⟨m, rfl⟩ := hd; rw [coeff_expand_mul]; exact norm_coeff_pentagonal_int_le_one m
      · rw [coeff_expand_of_not_dvd k hk _ hd, Int.cast_zero, norm_zero]; exact zero_le_one
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) hc
  have hqk : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk
  refine ⟨hs, ?_⟩
  have h0 : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ k * m) →
      (((expand k hk (pentagonalSeries ℤ)).coeff n : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    rw [coeff_expand_of_not_dvd k hk _ (fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩), Int.cast_zero, zero_mul]
  have hrew := (((mul_right_injective₀ hk).hasSum_iff h0).mpr hs.of_norm.hasSum).tsum_eq
  rw [← (eval_pentagonalSeries_int hqk).2, ← hrew]
  exact tsum_congr fun m ↦ by dsimp only [Function.comp_def]; rw [coeff_expand_mul, pow_mul]

/-- Analytic generating function identity $\sum_{n=0}^\infty dp(n) q^n = f_2 f_3 / (f_1 f_4 f_6)$
on the open unit disk $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem dombosPartitionSeries_analytic_gf2 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (dombosPartitionCount n : 𝕜) * q ^ n) ∧
      (∑' n : ℕ, (dombosPartitionCount n : 𝕜) * q ^ n) =
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) /
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
            TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)) := by
  refine ⟨summable_dombosPartitionCount_mul_pow hq, ?_⟩
  have hsD : Summable fun n : ℕ ↦ ‖(((dombosPartitionSeries ℤ).coeff n : ℤ) : 𝕜) * q ^ n‖ := by
    simpa only [coeff_dombosPartitionSeries, Int.cast_natCast] using
      summable_norm_dombosPartitionCount_mul_pow hq
  have ⟨hs1, he1⟩ := eval_pentagonalSeries_int hq
  have ⟨hs2, he2⟩ := eval_expand_pentagonalSeries_int (NeZero.ne 2) hq
  have ⟨hs3, he3⟩ := eval_expand_pentagonalSeries_int (NeZero.ne 3) hq
  have ⟨hs4, he4⟩ := eval_expand_pentagonalSeries_int (NeZero.ne 4) hq
  have ⟨hs6, he6⟩ := eval_expand_pentagonalSeries_int (NeZero.ne 6) hq
  have ⟨hsD1, heD1⟩ := eval_intSeries_mul hsD hs1
  have ⟨hsD14, heD14⟩ := eval_intSeries_mul hsD1 hs4
  have ⟨_, heLHS⟩ := eval_intSeries_mul hsD14 hs6
  have ⟨_, heRHS⟩ := eval_intSeries_mul hs2 hs3
  rw [dombosPartitionSeries_mul_gf2 ℤ] at heLHS
  have hrel : (∑' n : ℕ, (dombosPartitionCount n : 𝕜) * q ^ n) *
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) := by
    have hd_cast : (∑' n : ℕ, (((dombosPartitionSeries ℤ).coeff n : ℤ) : 𝕜) * q ^ n) =
        ∑' n : ℕ, (dombosPartitionCount n : 𝕜) * q ^ n :=
      tsum_congr fun n ↦ by rw [coeff_dombosPartitionSeries, Int.cast_natCast]
    calc (∑' n : ℕ, (dombosPartitionCount n : 𝕜) * q ^ n) *
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
            TauCeti.qPochhammerInf (q ^ 6) (q ^ 6))
        = (∑' n : ℕ, (((dombosPartitionSeries ℤ).coeff n : ℤ) : 𝕜) * q ^ n) *
            TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
            TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) := by rw [hd_cast]; ring
      _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) := by
          rw [← he1, ← he4, ← he6, ← heD1, ← heD14, ← heLHS, heRHS, he2, he3]
  have hne1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  exact eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hne1
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq6)) hrel

/-- Analytic infinite-product generating function identity
$\sum_{n=0}^\infty dp(n) q^n = ((q; q^6)_\infty (q^5; q^6)_\infty (q^4; q^4)_\infty)^{-1}$ on the
open unit disk $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem dombosPartitionSeries_analytic_gf1 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (dombosPartitionCount n : 𝕜) * q ^ n) ∧
      (∑' n : ℕ, (dombosPartitionCount n : 𝕜) * q ^ n) =
        (TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ := by
  have ⟨hs, hgf2⟩ := dombosPartitionSeries_analytic_gf2 hq
  refine ⟨hs, ?_⟩
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hev1 : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simpa only [← sq] using QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  have hev3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) =
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 6) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3) hq3
    rwa [show (q ^ 3) ^ 2 = q ^ 6 by ring, show q ^ 3 * q ^ 3 = q ^ 6 by ring] at h
  have hcub : TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 6) *
        TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) := by
    simpa only [show (q ^ 2) ^ 3 = q ^ 6 by ring, show q * q ^ 2 = q ^ 3 by ring,
      show q * (q ^ 2) ^ 2 = q ^ 5 by ring] using QCalculus.qPochhammerInf_eq_mul_cube q hq2
  have hprod : TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) =
      (TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6)) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) := by
    rw [hev1, hcub, hev3]; ring
  have hne23 :
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3)
  rw [hgf2]
  calc (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 6))
      = (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) /
          ((TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) *
            TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) *
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ 3) (q ^ 3))) := by
        congr 1
        calc TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
              TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)
            = (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)) *
                TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by ring
          _ = _ := by rw [hprod]; ring
    _ = 1 / (TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) := by
        simpa only [one_mul] using mul_div_mul_right (1 : 𝕜)
          (TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) *
            TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) hne23
    _ = (TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ := one_div _

end AnalyticUnitDisk

/-! ### 5. Low-Index Evaluations and Congruence Witnesses -/

section LowIndexEvaluations

private def pentLowCoeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else if m = 1 then -1 else if m = 2 then -1 else if m = 5 then 1
  else if m = 7 then 1 else if m = 12 then -1 else if m = 15 then -1 else 0

private lemma coeff_pentagonalSeries_eq_pentLowCoeff {m : ℕ} (hm : m < 17) :
    (pentagonalSeries ℤ).coeff m = pentLowCoeff m := by
  by_cases hp : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hp
    have h2 : k * (3 * k - 1) ≤ 32 := by
      rw [← two_mul_natCast_pentagonal]
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hm)
    have hlo : -3 ≤ k := by
      by_contra! hlt
      have hk4 : k ≤ -4 := by omega
      nlinarith
    have hhi : k ≤ 3 := by
      by_contra! hlt
      have hk4 : 4 ≤ k := by omega
      nlinarith
    have hk : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [coeff_pentagonalSeries_pentagonal]
        norm_num [pentagonal_def, pentLowCoeff, Int.coe_negOnePow]
  · rw [coeff_pentagonalSeries_eq_zero ℤ hp]
    have hne (k : ℤ) : m ≠ pentagonal k := fun h ↦ hp ⟨k, h.symm⟩
    have h0 : m ≠ 0 := by simpa [pentagonal_def] using hne 0
    have h1 : m ≠ 1 := by simpa [pentagonal_def] using hne 1
    have h2 : m ≠ 2 := by simpa [pentagonal_def] using hne (-1)
    have h5 : m ≠ 5 := by simpa [pentagonal_def] using hne 2
    have h7 : m ≠ 7 := by simpa [pentagonal_def] using hne (-2)
    have h12 : m ≠ 12 := by simpa [pentagonal_def] using hne 3
    have h15 : m ≠ 15 := by simpa [pentagonal_def] using hne (-3)
    simp [pentLowCoeff, h0, h1, h2, h5, h7, h12, h15]

private def expandPentLowCoeff (d m : ℕ) : ℤ := if d ∣ m then pentLowCoeff (m / d) else 0

private lemma coeff_expand_pentagonalSeries_eq_low {d m : ℕ} (hd : d ≠ 0) (hm : m < 17) :
    (expand d hd (pentagonalSeries ℤ)).coeff m = expandPentLowCoeff d m := by
  dsimp only [expandPentLowCoeff]
  by_cases h : d ∣ m
  · simp only [h, ↓reduceIte]
    obtain ⟨q, rfl⟩ := h
    rw [coeff_expand_mul, Nat.mul_div_right q (Nat.pos_of_ne_zero hd),
      coeff_pentagonalSeries_eq_pentLowCoeff
        (by have := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hd); omega)]
  · simp only [h, ↓reduceIte, coeff_expand_of_not_dvd d hd _ h]

private def dombosLowTable : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4
  | 8 => 6 | 9 => 7 | 10 => 8 | 11 => 10 | 12 => 14 | 13 => 17 | 14 => 19
  | 15 => 23 | 16 => 30 | _ => 0

private def convLow (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), a j * b (n - j)

private lemma coeff_mul_eq_convLow {F G : PowerSeries ℤ} {a b : ℕ → ℤ}
    (ha : ∀ m < 17, F.coeff m = a m) (hb : ∀ m < 17, G.coeff m = b m) {n : ℕ} (hn : n < 17) :
    (F * G).coeff n = convLow a b n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convLow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [ha j (by omega), hb (n - j) (by omega)]

private lemma dombosLowTable_check :
    ∀ k : Fin 17,
      convLow (convLow (convLow (fun m ↦ (dombosLowTable m : ℤ)) pentLowCoeff)
        (expandPentLowCoeff 4)) (expandPentLowCoeff 6) k.1 =
      convLow (expandPentLowCoeff 2) (expandPentLowCoeff 3) k.1 := by decide

private lemma dombosPartitionCount_eq_lowTable {n : ℕ} (hn : n < 17) :
    dombosPartitionCount n = dombosLowTable n := by
  let P : PowerSeries ℤ := PowerSeries.mk fun m ↦ (dombosLowTable m : ℤ)
  set D : PowerSeries ℤ := pentagonalSeries ℤ *
    expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ)
  have hccD : constantCoeff D = 1 := by simp [D]
  have hPD_eq : ∀ k < 17, (P * D).coeff k = (dombosPartitionSeries ℤ * D).coeff k := by
    intro k hk
    have hmul_D : dombosPartitionSeries ℤ * D =
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
          expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) := by
      simpa only [D, mul_assoc] using dombosPartitionSeries_mul_gf2 ℤ
    rw [hmul_D]
    have hP1 : ∀ m < 17, (P * pentagonalSeries ℤ).coeff m =
        convLow (fun i ↦ (dombosLowTable i : ℤ)) pentLowCoeff m :=
      fun m hm ↦ coeff_mul_eq_convLow (fun i _ ↦ PowerSeries.coeff_mk i _)
        (fun _ hi ↦ coeff_pentagonalSeries_eq_pentLowCoeff hi) hm
    have hP14 : ∀ m < 17,
        (P * pentagonalSeries ℤ * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)).coeff m =
        convLow (convLow (fun i ↦ (dombosLowTable i : ℤ)) pentLowCoeff)
          (expandPentLowCoeff 4) m :=
      fun m hm ↦ coeff_mul_eq_convLow hP1
        (fun _ hi ↦ coeff_expand_pentagonalSeries_eq_low (NeZero.ne 4) hi) hm
    have hassoc : P * D =
        P * pentagonalSeries ℤ * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) := by dsimp only [D]; ring
    rw [hassoc,
      coeff_mul_eq_convLow hP14
        (fun _ hi ↦ coeff_expand_pentagonalSeries_eq_low (NeZero.ne 6) hi) hk,
      coeff_mul_eq_convLow
        (fun _ hi ↦ coeff_expand_pentagonalSeries_eq_low (NeZero.ne 2) hi)
        (fun _ hi ↦ coeff_expand_pentagonalSeries_eq_low (NeZero.ne 3) hi) hk]
    exact dombosLowTable_check ⟨k, hk⟩
  have hcancel : ∀ F : PowerSeries ℤ, F * D * invOfUnit D 1 = F := fun F ↦ by
    rw [mul_assoc, mul_invOfUnit _ 1 hccD, mul_one]
  have hcoeff : (P * D * invOfUnit D 1).coeff n =
      (dombosPartitionSeries ℤ * D * invOfUnit D 1).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [hPD_eq ab.1 (by omega)]
  rw [hcancel P, hcancel (dombosPartitionSeries ℤ), PowerSeries.coeff_mk,
    coeff_dombosPartitionSeries] at hcoeff
  exact Nat.cast_injective hcoeff.symm

/-- Exact evaluation $dp(2) = 1$ (only $1 + 1$, since $2$ is not a Dombos part). -/
theorem dombosPartitionCount_two : dombosPartitionCount 2 = 1 :=
  dombosPartitionCount_eq_lowTable (by decide)

/-- Exact evaluation $dp(3) = 1$ (only $1 + 1 + 1$, since $2$ and $3$ are not Dombos parts). -/
theorem dombosPartitionCount_three : dombosPartitionCount 3 = 1 :=
  dombosPartitionCount_eq_lowTable (by decide)

/-- Exact evaluation $dp(4) = 2$ (partitions $4$ and $1 + 1 + 1 + 1$, witnessing $2 \mid dp(4)$ and
$4 \nmid dp(4)$). -/
theorem dombosPartitionCount_four : dombosPartitionCount 4 = 2 :=
  dombosPartitionCount_eq_lowTable (by decide)

/-- Exact evaluation $dp(7) = 4$ (witnessing $dp(7) \equiv dp(1) = 1 \pmod{3}$). -/
theorem dombosPartitionCount_seven : dombosPartitionCount 7 = 4 :=
  dombosPartitionCount_eq_lowTable (by decide)

/-- Exact evaluation $dp(10) = 8$ (witnessing $4 \mid dp(10)$ at $18 \cdot 0 + 10$). -/
theorem dombosPartitionCount_ten : dombosPartitionCount 10 = 8 :=
  dombosPartitionCount_eq_lowTable (by decide)

/-- Exact evaluation $dp(16) = 30$ (witnessing $3 \mid dp(16)$ at $27 \cdot 0 + 16$). -/
theorem dombosPartitionCount_sixteen : dombosPartitionCount 16 = 30 :=
  dombosPartitionCount_eq_lowTable (by decide)

end LowIndexEvaluations

end Papers.arxiv_2606_17440
