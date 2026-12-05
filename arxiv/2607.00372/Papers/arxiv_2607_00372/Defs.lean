module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Preliminaries, Averaging Toolkit, and Open Conjectures for Product-Set Projections

This module develops the preliminary inequalities, projection-image bridges, symmetric-difference
and finite-field averaging identities, and open Euclidean conjectures for the formalization of
Guo-Dong Hong, Chong-Wei Liang, and Chun-Yen Shen, *"Peres--Schlag's nonempty-interior problem
and a shifted-product variant for product sets"* (`arXiv:2607.00372v1`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2607_00372.three_div_two_mul_sub_one_lt_two_div`: strict exponent comparison
  `3 / (2n - 1) < 2 / n` for all `n ≥ 3`.
* `Papers.arxiv_2607_00372.card_add_ge_min`, `Papers.arxiv_2607_00372.intCast_card_add_ge_min`:
  additive Cauchy--Davenport lower bound for nonempty subsets of `ZMod p` when `p` is prime.
* `Papers.arxiv_2607_00372.card_empty_add_univ_lt_min`,
  `Papers.arxiv_2607_00372.exists_empty_counterexample_cauchy_davenport`:
  counterexamples showing that the nonemptiness hypothesis cannot be omitted in the additive
  Cauchy--Davenport bound.
* `Papers.arxiv_2607_00372.mul_eq_univ_erase_zero_of_card_add_gt`: multiplicative pigeonhole /
  Cauchy--Davenport covering `A' * B' = (ZMod p) \ {0}` for subsets of `(ZMod p) \ {0}` with
  `#A' + #B' > p - 1`.
* `Papers.arxiv_2607_00372.add_smul_eq_univ_of_half_le`: elementary half-density dilated-sumset
  covering `A + t • A = Finset.univ` whenever `#A ≥ (p + 1) / 2` and `t ≠ 0`.
* `Papers.arxiv_2607_00372.sum_smul_eq_image_piFinset`,
  `Papers.arxiv_2607_00372.add_sum_smul_eq_sum_cons`,
  `Papers.arxiv_2607_00372.prod_vadd_eq_image_piFinset`,
  `Papers.arxiv_2607_00372.prod_vadd_eq_image_pi`: bridges between iterated
  pointwise sumsets / shifted product sets and images of Cartesian powers `A^n` under linear and
  shifted-product projection maps.
* `Papers.arxiv_2607_00372.card_symmDiff_add_two_mul_card_inter`,
  `Papers.arxiv_2607_00372.card_symmDiff_eq_two_mul_sub`,
  `Papers.arxiv_2607_00372.card_symmDiff_triangle`,
  `Papers.arxiv_2607_00372.card_symmDiff_triangle3`,
  `Papers.arxiv_2607_00372.card_symmDiff_image_of_injective`,
  `Papers.arxiv_2607_00372.card_symmDiff_perm`: cardinality identities
  and triangle inequalities for symmetric differences of finite sets.
* `Papers.arxiv_2607_00372.sum_card_symmDiff_vadd`,
  `Papers.arxiv_2607_00372.sum_card_symmDiff_vadd_self`,
  `Papers.arxiv_2607_00372.sum_erase_zero_card_symmDiff_vadd_self`,
  `Papers.arxiv_2607_00372.sum_erase_zero_card_symmDiff_smul`:
  translation and nonzero-dilation symmetric-difference averaging identities over `ZMod p`.
* `Papers.arxiv_2607_00372.dimH_le_one`, `Papers.arxiv_2607_00372.toReal_dimH_le_one` (together
  with `Real.dimH_ne_top` from Mathlib): upper bounds showing that `dimH A ≤ 1` and `dimH A ≠ ⊤`
  for every `A : Set ℝ`.
* `Papers.arxiv_2607_00372.LinearProjectionInteriorConjecture`,
  `Papers.arxiv_2607_00372.linearProjectionInteriorConjecture_def`,
  `Papers.arxiv_2607_00372.linearProjectionInteriorConjecture_iff`,
  `Papers.arxiv_2607_00372.linearProjectionInteriorConjecture_iff_ennreal`: open conjecture on
  nonempty interior of dilated sumsets `A + t₂ • A + ⋯ + tₙ • A` of Borel sets `A ⊆ ℝ` below
  Hausdorff dimension `2 / n`.
* `Papers.arxiv_2607_00372.ShiftedProductInteriorConjecture`,
  `Papers.arxiv_2607_00372.shiftedProductInteriorConjecture_def`,
  `Papers.arxiv_2607_00372.shiftedProductInteriorConjecture_iff`,
  `Papers.arxiv_2607_00372.shiftedProductInteriorConjecture_iff_ennreal`: open conjecture on
  nonempty interior of shifted product sets `(t₁ + A)⋯(tₙ + A)` of Borel sets `A ⊆ ℝ` below
  Hausdorff dimension `2 / n`.

## Source correspondence

* Section 1 (`arXiv:2607.00372v1`, lines 147--204):
  `Papers.arxiv_2607_00372.three_div_two_mul_sub_one_lt_two_div`,
  `Papers.arxiv_2607_00372.sum_smul_eq_image_piFinset`,
  `Papers.arxiv_2607_00372.add_sum_smul_eq_sum_cons`,
  `Papers.arxiv_2607_00372.prod_vadd_eq_image_piFinset`,
  `Papers.arxiv_2607_00372.prod_vadd_eq_image_pi`,
  `Papers.arxiv_2607_00372.add_smul_eq_univ_of_half_le`.
* Conjecture 1.3 (`\label{conj:linear-projection-interior}`, `arXiv:2607.00372v1`,
  lines 256--266): `Papers.arxiv_2607_00372.LinearProjectionInteriorConjecture`,
  `Papers.arxiv_2607_00372.linearProjectionInteriorConjecture_def`,
  `Papers.arxiv_2607_00372.linearProjectionInteriorConjecture_iff`,
  `Papers.arxiv_2607_00372.linearProjectionInteriorConjecture_iff_ennreal`.
* Conjecture 1.7 (`\label{conj:shifted-product-interior}`, `arXiv:2607.00372v1`, lines 328--338):
  `Papers.arxiv_2607_00372.ShiftedProductInteriorConjecture`,
  `Papers.arxiv_2607_00372.shiftedProductInteriorConjecture_def`,
  `Papers.arxiv_2607_00372.shiftedProductInteriorConjecture_iff`,
  `Papers.arxiv_2607_00372.shiftedProductInteriorConjecture_iff_ennreal`.
* Proposition 2.1 (`\label{prop:CD-ineq}`, `arXiv:2607.00372v1`, lines 391--399):
  `Papers.arxiv_2607_00372.card_add_ge_min`, `Papers.arxiv_2607_00372.intCast_card_add_ge_min`,
  `Papers.arxiv_2607_00372.mul_eq_univ_erase_zero_of_card_add_gt`.
* Section 3 (`\eqref{eq:half-density-dilated-translation-average}`,
  `\eqref{eq:half-density-dilated-dilation-average}`, `arXiv:2607.00372v1`, lines 478--580) and
  Section 4 (lines 809--930): symmetric-difference cardinality lemmas and `ZMod` averaging
  identities.
-/

@[expose] public section

open MeasureTheory
open scoped Pointwise ENNReal symmDiff Finset

namespace Papers.arxiv_2607_00372

/-! ### Exponent comparison -/

/-- For every natural number `n ≥ 3`, the improved covering exponent `3 / (2n - 1)` is strictly
smaller than the direct product-set threshold `2 / n`. -/
theorem three_div_two_mul_sub_one_lt_two_div {n : ℕ} (hn : 3 ≤ n) :
    (3 : ℝ) / (2 * (n : ℝ) - 1) < 2 / (n : ℝ) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-! ### Cauchy--Davenport inequalities and elementary half-density covering -/

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The additive Cauchy--Davenport inequality in `ZMod p` for prime `p`: for nonempty subsets
`A, B ⊆ ZMod p`, the sumset `A + B` has cardinality at least `min (#A + #B - 1) p`. -/
theorem card_add_ge_min {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min (#A + #B - 1) p ≤ #(A + B) := by
  rw [min_comm]
  exact ZMod.cauchy_davenport Fact.out hA hB

/-- Integer-cast formulation of the additive Cauchy--Davenport inequality in `ZMod p` for prime
`p` and nonempty subsets `A, B ⊆ ZMod p`, avoiding natural-number subtraction truncation. -/
theorem intCast_card_add_ge_min {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min ((#A : ℤ) + (#B : ℤ) - 1) (p : ℤ) ≤ (#(A + B) : ℤ) := by
  have hcd := card_add_ge_min hA hB
  have hpos : 0 < #A := hA.card_pos
  omega

end Prime

/-- For every prime `p`, taking `A = ∅` and `B = Finset.univ` in `ZMod p` gives
`#(A + B) = 0 < p - 1 = min (#A + #B - 1) p` over `ℤ`, showing that nonemptiness is essential in
the additive Cauchy--Davenport inequality. -/
theorem card_empty_add_univ_lt_min (p : ℕ) [Fact p.Prime] :
    (#((∅ : Finset (ZMod p)) + Finset.univ) : ℤ) <
      min ((#(∅ : Finset (ZMod p)) : ℤ) + (#(Finset.univ : Finset (ZMod p)) : ℤ) - 1)
        (p : ℤ) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  simp only [Finset.empty_add, Finset.card_empty, Nat.cast_zero, zero_add, Finset.card_univ,
    ZMod.card]
  omega

/-- Concrete prime witness (`p = 3`, `A = ∅`, `B = Finset.univ`) refuting the unguarded additive
Cauchy--Davenport inequality without nonemptiness hypotheses. -/
theorem exists_empty_counterexample_cauchy_davenport :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A B : Finset (ZMod p)),
      (#(A + B) : ℤ) < min ((#A : ℤ) + (#B : ℤ) - 1) (p : ℤ) := by
  let hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨3, hp3, ∅, Finset.univ, card_empty_add_univ_lt_min 3⟩

section PrimeCovering

variable {p : ℕ} [Fact p.Prime]

/-- Multiplicative pigeonhole covering in `(ZMod p)ˣ` for prime `p`: if `A', B' ⊆ ZMod p` avoid
`0` and satisfy `p - 1 < #A' + #B'`, then their pointwise product equals `Finset.univ.erase 0`. -/
theorem mul_eq_univ_erase_zero_of_card_add_gt {A' B' : Finset (ZMod p)}
    (hA' : (0 : ZMod p) ∉ A') (hB' : (0 : ZMod p) ∉ B') (hcard : p - 1 < #A' + #B') :
    A' * B' = Finset.univ.erase 0 := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro z hz
    rcases Finset.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_erase.mpr ⟨mul_ne_zero (ne_of_mem_of_not_mem ha hA')
      (ne_of_mem_of_not_mem hb hB'), Finset.mem_univ _⟩
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    let C : Finset (ZMod p) := B'.image (fun b ↦ x * b⁻¹)
    have hinj : Function.Injective (fun b : ZMod p ↦ x * b⁻¹) :=
      (mul_right_injective₀ hx0).comp inv_injective
    have hC_card : #C = #B' := Finset.card_image_of_injective B' hinj
    have hA'_sub : A' ⊆ Finset.univ.erase 0 := fun a ha ↦
      Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hA', Finset.mem_univ a⟩
    have hC_sub : C ⊆ Finset.univ.erase 0 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
      have hb0 : b ≠ 0 := ne_of_mem_of_not_mem hb hB'
      exact Finset.mem_erase.mpr ⟨mul_ne_zero hx0 (inv_ne_zero hb0), Finset.mem_univ _⟩
    have hnot_disj : ¬ Disjoint A' C := by
      intro hdisj
      have hunion_sub : A' ∪ C ⊆ Finset.univ.erase 0 := Finset.union_subset hA'_sub hC_sub
      have hunion_le : #(A' ∪ C) ≤ #(Finset.univ.erase (0 : ZMod p)) :=
        Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, hC_card,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card] at hunion_le
      omega
    rcases Finset.not_disjoint_iff.mp hnot_disj with ⟨a, ha, haC⟩
    rcases Finset.mem_image.mp haC with ⟨b, hb, rfl⟩
    have hb0 : b ≠ 0 := ne_of_mem_of_not_mem hb hB'
    have hmul : x * b⁻¹ * b = x := inv_mul_cancel_right₀ hb0 x
    exact hmul ▸ Finset.mul_mem_mul ha hb

/-- Elementary half-density universal covering in `ZMod p` for prime `p`: if
`((p : ℝ) + 1) / 2 ≤ #A`, then `A + t • A = Finset.univ` for every nonzero `t : ZMod p`. -/
theorem add_smul_eq_univ_of_half_le {A : Finset (ZMod p)}
    (hA : ((p : ℝ) + 1) / 2 ≤ (#A : ℝ)) {t : ZMod p} (ht : t ≠ 0) :
    A + t • A = Finset.univ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2A_real : (p : ℝ) + 1 ≤ 2 * (#A : ℝ) := by linarith
  have h2A : p + 1 ≤ 2 * #A := by exact_mod_cast h2A_real
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have htA_card : #(t • A) = #A :=
    Finset.card_image_of_injective A (mul_right_injective₀ ht)
  have htAne : (t • A).Nonempty := Finset.card_pos.mp (htA_card.symm ▸ hAne.card_pos)
  have hcd := card_add_ge_min hAne htAne
  rw [htA_card] at hcd
  have hge_p : p ≤ #(A + t • A) := by omega
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simpa [ZMod.card] using hge_p

end PrimeCovering

/-! ### Bridges between pointwise expressions and projection images -/

section ProjectionBridges

/-- For `n ≥ 1` and any commutative ring `R`, the `n`-fold dilated sumset `∑ i, t i • A` equals the
image of the `n`-fold Cartesian power `A^n` under the linear form `x ↦ ∑ i, t i * x i`. -/
theorem sum_smul_eq_image_piFinset {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (hn : 1 ≤ n) (t : Fin n → R) (A : Finset R) :
    (∑ i : Fin n, t i • A) =
      (Fintype.piFinset fun _ : Fin n ↦ A).image (fun x ↦ ∑ i : Fin n, t i * x i) := by
  revert t
  refine Nat.le_induction ?_ ?_ n hn
  · intro t
    ext y
    simp only [Fin.sum_univ_one, Finset.mem_smul_finset, smul_eq_mul, Finset.mem_image,
      Fintype.mem_piFinset]
    exact ⟨fun ⟨a, ha, hta⟩ ↦ ⟨fun _ ↦ a, fun _ ↦ ha, hta⟩,
      fun ⟨x, hx, htx⟩ ↦ ⟨x 0, hx 0, htx⟩⟩
  · intro m _ ih t
    rw [Fin.sum_univ_succ, ih (fun i ↦ t i.succ)]
    ext y
    simp only [Finset.mem_add, Finset.mem_smul_finset, smul_eq_mul, Finset.mem_image,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, ⟨a₀, ha₀, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨Fin.cons a₀ x', fun j ↦ Fin.cases ha₀ hx' j, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    · rintro ⟨x, hx, rfl⟩
      rw [Fin.sum_univ_succ]
      exact ⟨t 0 * x 0, ⟨x 0, hx 0, rfl⟩, ∑ i : Fin m, t i.succ * x i.succ,
        ⟨fun i ↦ x i.succ, fun i ↦ hx i.succ, rfl⟩, rfl⟩

/-- Normalizing the leading coefficient to `1`, `A + ∑ i : Fin m, t i • A` equals the `(m + 1)`-fold
dilated sumset `∑ i : Fin (m + 1), Fin.cons 1 t i • A`. -/
theorem add_sum_smul_eq_sum_cons {R : Type*} [CommRing R] [DecidableEq R] {m : ℕ}
    (t : Fin m → R) (A : Finset R) :
    A + (∑ i : Fin m, t i • A) = ∑ i : Fin (m + 1), Fin.cons (α := fun _ ↦ R) 1 t i • A := by
  rw [Fin.sum_univ_succ, Fin.cons_zero, one_smul]
  simp only [Fin.cons_succ]

/-- For `n ≥ 1` and any commutative ring `R`, the `n`-fold shifted product `∏ i, (t i +ᵥ A)` of a
finite set `A` equals the image of `A^n` under the shifted-product map `x ↦ ∏ i, (t i + x i)`. -/
theorem prod_vadd_eq_image_piFinset {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (hn : 1 ≤ n) (t : Fin n → R) (A : Finset R) :
    (∏ i : Fin n, (t i +ᵥ A)) =
      (Fintype.piFinset fun _ : Fin n ↦ A).image (fun x ↦ ∏ i : Fin n, (t i + x i)) := by
  revert t
  refine Nat.le_induction ?_ ?_ n hn
  · intro t
    ext y
    simp only [Fin.prod_univ_one, Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_image,
      Fintype.mem_piFinset]
    exact ⟨fun ⟨a, ha, hta⟩ ↦ ⟨fun _ ↦ a, fun _ ↦ ha, hta⟩,
      fun ⟨x, hx, htx⟩ ↦ ⟨x 0, hx 0, htx⟩⟩
  · intro m _ ih t
    rw [Fin.prod_univ_succ, ih (fun i ↦ t i.succ)]
    ext y
    simp only [Finset.mem_mul, Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_image,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, ⟨a₀, ha₀, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨Fin.cons a₀ x', fun j ↦ Fin.cases ha₀ hx' j, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    · rintro ⟨x, hx, rfl⟩
      rw [Fin.prod_univ_succ]
      exact ⟨t 0 + x 0, ⟨x 0, hx 0, rfl⟩, ∏ i : Fin m, (t i.succ + x i.succ),
        ⟨fun i ↦ x i.succ, fun i ↦ hx i.succ, rfl⟩, rfl⟩

/-- For `n ≥ 1` and any commutative ring `R`, the `n`-fold pointwise shifted product
`∏ i, (t i +ᵥ A)` of `A : Set R` equals the image of `Set.pi Set.univ (fun _ ↦ A)` under the
shifted-product map `x ↦ ∏ i, (t i + x i)`. -/
theorem prod_vadd_eq_image_pi {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (t : Fin n → R) (A : Set R) :
    (∏ i : Fin n, (t i +ᵥ A)) =
      (fun x : Fin n → R ↦ ∏ i : Fin n, (t i + x i)) '' Set.pi Set.univ (fun _ ↦ A) := by
  revert t
  refine Nat.le_induction ?_ ?_ n hn
  · intro t
    ext y
    simp only [Fin.prod_univ_one, Set.mem_vadd_set, vadd_eq_add, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun ⟨a, ha, hta⟩ ↦ ⟨fun _ ↦ a, fun _ ↦ ha, hta⟩,
      fun ⟨x, hx, htx⟩ ↦ ⟨x 0, hx 0, htx⟩⟩
  · intro m _ ih t
    rw [Fin.prod_univ_succ, ih (fun i ↦ t i.succ)]
    ext y
    simp only [Set.mem_mul, Set.mem_vadd_set, vadd_eq_add, Set.mem_image, Set.mem_univ_pi]
    constructor
    · rintro ⟨_, ⟨a₀, ha₀, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨Fin.cons a₀ x', fun j ↦ Fin.cases ha₀ hx' j, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    · rintro ⟨x, hx, rfl⟩
      rw [Fin.prod_univ_succ]
      exact ⟨t 0 + x 0, ⟨x 0, hx 0, rfl⟩, ∏ i : Fin m, (t i.succ + x i.succ),
        ⟨fun i ↦ x i.succ, fun i ↦ hx i.succ, rfl⟩, rfl⟩

end ProjectionBridges

/-! ### Symmetric-difference cardinality toolkit -/

section SymmDiffCard

open Finset

variable {α β : Type*} [DecidableEq α]

/-- For finite sets `X, Y`, `#(X ∆ Y) + 2 * #(X ∩ Y) = #X + #Y`. -/
theorem card_symmDiff_add_two_mul_card_inter (X Y : Finset α) :
    #(X ∆ Y) + 2 * #(X ∩ Y) = #X + #Y := by
  have h1 : #(X ∆ Y) = #(X \ Y) + #(Y \ X) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have hX : #(X \ Y) + #(X ∩ Y) = #X := card_sdiff_add_card_inter X Y
  have hY : #(Y \ X) + #(X ∩ Y) = #Y := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter Y X
  omega

/-- When `#X = #Y`, the cardinality of `X ∆ Y` equals `2 * #X - 2 * #(X ∩ Y)`. -/
theorem card_symmDiff_eq_two_mul_sub {X Y : Finset α} (h : #X = #Y) :
    #(X ∆ Y) = 2 * #X - 2 * #(X ∩ Y) := by
  have hsum := card_symmDiff_add_two_mul_card_inter X Y
  omega

/-- Triangle inequality for the symmetric-difference distance `#(X ∆ Z)` on `Finset α`. -/
theorem card_symmDiff_triangle (X Y Z : Finset α) :
    #(X ∆ Z) ≤ #(X ∆ Y) + #(Y ∆ Z) :=
  (card_le_card (symmDiff_triangle X Y Z)).trans (card_union_le (X ∆ Y) (Y ∆ Z))

/-- Three-step triangle inequality `#(X ∆ W) ≤ #(X ∆ Y) + #(Y ∆ Z) + #(Z ∆ W)` on `Finset α`. -/
theorem card_symmDiff_triangle3 (X Y Z W : Finset α) :
    #(X ∆ W) ≤ #(X ∆ Y) + #(Y ∆ Z) + #(Z ∆ W) :=
  calc
    #(X ∆ W) ≤ #(X ∆ Z) + #(Z ∆ W) := card_symmDiff_triangle X Z W
    _ ≤ #(X ∆ Y) + #(Y ∆ Z) + #(Z ∆ W) :=
      Nat.add_le_add_right (card_symmDiff_triangle X Y Z) _

/-- Injective maps preserve the cardinality of the symmetric difference of finite sets. -/
theorem card_symmDiff_image_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (X Y : Finset α) :
    #(X.image f ∆ Y.image f) = #(X ∆ Y) := by
  rw [← image_symmDiff X Y hf, card_image_of_injective _ hf]

/-- Permutations of `α` preserve the cardinality of the symmetric difference of finite sets. -/
theorem card_symmDiff_perm (g : Equiv.Perm α) (X Y : Finset α) :
    #(X.map g.toEmbedding ∆ Y.map g.toEmbedding) = #(X ∆ Y) := by
  rw [map_eq_image, map_eq_image]
  exact card_symmDiff_image_of_injective g.injective X Y

end SymmDiffCard

/-! ### Finite-field translation and dilation averaging identities -/

section Averaging

private lemma sum_card_inter_vadd {p : ℕ} [NeZero p] (D E : Finset (ZMod p)) :
    (∑ b : ZMod p, #(D ∩ (b +ᵥ E))) = #D * #E := by
  have hinter : ∀ b : ZMod p, #(D ∩ (b +ᵥ E)) = ∑ x ∈ D, if x ∈ b +ᵥ E then 1 else 0 := by
    intro b
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  simp_rw [hinter]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod p,
      (∑ b : ZMod p, if x ∈ b +ᵥ E then 1 else 0) = #E := by
    intro x
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun b : ZMod p ↦ x ∈ b +ᵥ E) =
        E.image (fun e ↦ x - e) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_vadd_finset,
        vadd_eq_add, Finset.mem_image]
      exact ⟨fun ⟨e, he, hbe⟩ ↦ ⟨e, he, (eq_sub_of_add_eq hbe).symm⟩,
        fun ⟨e, he, hbe⟩ ↦ ⟨e, he, by rw [← hbe, sub_add_cancel]⟩⟩
    rw [hfilt]
    exact Finset.card_image_of_injective E sub_right_injective
  simp [hinner]

/-- Summing `#(D ∆ (b +ᵥ E))` over all translations `b : ZMod p` yields
`p * (#D + #E) - 2 * #D * #E`. -/
theorem sum_card_symmDiff_vadd {p : ℕ} [NeZero p] (D E : Finset (ZMod p)) :
    (∑ b : ZMod p, #(D ∆ (b +ᵥ E))) = p * (#D + #E) - 2 * #D * #E := by
  have hstep : ∀ b : ZMod p, #(D ∆ (b +ᵥ E)) + 2 * #(D ∩ (b +ᵥ E)) = #D + #E := by
    intro b
    simpa [Finset.card_vadd_finset] using card_symmDiff_add_two_mul_card_inter D (b +ᵥ E)
  have hsum : (∑ b : ZMod p, #(D ∆ (b +ᵥ E))) + 2 * (∑ b : ZMod p, #(D ∩ (b +ᵥ E))) =
      ∑ _b : ZMod p, (#D + #E) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ hstep b
  rw [sum_card_inter_vadd, ← mul_assoc, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at hsum
  omega

/-- Summing `#(A ∆ (v +ᵥ A))` over all translations `v : ZMod p` yields `2 * #A * (p - #A)`. -/
theorem sum_card_symmDiff_vadd_self {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    (∑ v : ZMod p, #(A ∆ (v +ᵥ A))) = 2 * #A * (p - #A) := by
  have h : p * (#A + #A) = 2 * #A * p := by ring
  rw [sum_card_symmDiff_vadd, h, ← mul_tsub]

/-- Summing `#(A ∆ (v +ᵥ A))` over all nonzero translations `v ∈ Finset.univ.erase 0` in `ZMod p`
yields `2 * #A * (p - #A)`. -/
theorem sum_erase_zero_card_symmDiff_vadd_self {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    (∑ v ∈ Finset.univ.erase (0 : ZMod p), #(A ∆ (v +ᵥ A))) = 2 * #A * (p - #A) := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun v : ZMod p ↦ #(A ∆ (v +ᵥ A)))
    (Finset.mem_univ (0 : ZMod p))
  simpa [sum_card_symmDiff_vadd_self] using hsplit

private lemma symmDiff_smul_eq_erase_zero {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {t : ZMod p} (ht : t ≠ 0) :
    A ∆ (t • A) = A.erase 0 ∆ (t • A.erase 0) := by
  ext x
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : ZMod p) ∈ t • A ↔ (0 : ZMod p) ∈ A := by
      simp only [Finset.mem_smul_finset, smul_eq_mul, mul_eq_zero, ht, false_or, exists_eq_right]
    have h0' : (0 : ZMod p) ∉ t • A.erase 0 := by
      simp only [Finset.mem_smul_finset, Finset.mem_erase, smul_eq_mul, mul_eq_zero, ht, false_or]
      rintro ⟨a, ⟨ha0, _⟩, rfl⟩
      exact ha0 rfl
    simp [Finset.mem_symmDiff, h0, h0']
  · have htA : x ∈ t • A ↔ x ∈ t • A.erase 0 := by
      simp only [Finset.mem_smul_finset, Finset.mem_erase, smul_eq_mul]
      refine ⟨fun ⟨a, ha, hta⟩ ↦ ⟨a, ⟨?_, ha⟩, hta⟩, fun ⟨a, ⟨_, ha⟩, hta⟩ ↦ ⟨a, ha, hta⟩⟩
      rintro rfl
      exact hx (by simpa using hta.symm)
    simp [Finset.mem_symmDiff, Finset.mem_erase, hx, htA]

private lemma sum_erase_zero_card_inter_smul {p : ℕ} [Fact p.Prime] (A' : Finset (ZMod p))
    (hA' : (0 : ZMod p) ∉ A') :
    (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A' ∩ (t • A'))) = #A' * #A' := by
  have hinter : ∀ t : ZMod p, #(A' ∩ (t • A')) = ∑ x ∈ A', if x ∈ t • A' then 1 else 0 := by
    intro t
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  simp_rw [hinter]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ A',
      (∑ t ∈ Finset.univ.erase (0 : ZMod p), if x ∈ t • A' then 1 else 0) = #A' := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_mem_of_not_mem hx hA'
    rw [← Finset.card_filter]
    have hfilt : ((Finset.univ.erase (0 : ZMod p)).filter fun t ↦ x ∈ t • A') =
        A'.image (fun a ↦ x * a⁻¹) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_smul_finset, smul_eq_mul, Finset.mem_image]
      constructor
      · rintro ⟨_, a, ha, hta⟩
        have ha0 : a ≠ 0 := ne_of_mem_of_not_mem ha hA'
        exact ⟨a, ha, by rw [← hta, mul_inv_cancel_right₀ ha0]⟩
      · rintro ⟨a, ha, rfl⟩
        have ha0 : a ≠ 0 := ne_of_mem_of_not_mem ha hA'
        exact ⟨mul_ne_zero hx0 (inv_ne_zero ha0), a, ha, inv_mul_cancel_right₀ ha0 x⟩
    rw [hfilt]
    exact Finset.card_image_of_injective A' ((mul_right_injective₀ hx0).comp inv_injective)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Summing `#(A ∆ (t • A))` over all nonzero dilations `t ∈ Finset.univ.erase 0` in `ZMod p` for
prime `p` yields `2 * #(A.erase 0) * (p - 1 - #(A.erase 0))`. -/
theorem sum_erase_zero_card_symmDiff_smul {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A ∆ (t • A))) =
      2 * #(A.erase 0) * (p - 1 - #(A.erase 0)) := by
  set A' := A.erase 0
  have hcongr : (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A ∆ (t • A))) =
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A' ∆ (t • A')) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [symmDiff_smul_eq_erase_zero A (Finset.mem_erase.mp ht).1]
  rw [hcongr]
  have hstep : ∀ t ∈ Finset.univ.erase (0 : ZMod p),
      #(A' ∆ (t • A')) + 2 * #(A' ∩ (t • A')) = 2 * #A' := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hcard : #(t • A') = #A' :=
      Finset.card_image_of_injective A' (mul_right_injective₀ ht0)
    have h := card_symmDiff_add_two_mul_card_inter A' (t • A')
    omega
  have hsum : (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A' ∆ (t • A'))) +
      2 * (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A' ∩ (t • A'))) =
      ∑ _t ∈ Finset.univ.erase (0 : ZMod p), 2 * #A' := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hstep
  rw [sum_erase_zero_card_inter_smul A' (Finset.notMem_erase 0 A), ← mul_assoc, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  have hmul : (p - 1) * (2 * #A') = 2 * #A' * (p - 1) := by ring
  rw [hmul] at hsum
  have hsub : (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A' ∆ (t • A'))) =
      2 * #A' * (p - 1) - 2 * #A' * #A' := by omega
  rw [hsub, ← mul_tsub]

end Averaging

/-! ### Hausdorff dimension bounds on `ℝ` and open Euclidean conjectures -/

/-- Every subset `A ⊆ ℝ` has Hausdorff dimension at most `1`. -/
theorem dimH_le_one (A : Set ℝ) : dimH A ≤ 1 :=
  (dimH_mono (Set.subset_univ A)).trans_eq Real.dimH_univ

/-- Every subset `A ⊆ ℝ` has real-valued Hausdorff dimension `(dimH A).toReal ≤ 1`. -/
theorem toReal_dimH_le_one (A : Set ℝ) : (dimH A).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (dimH_le_one A)

/-- Open conjecture on linear projections of product sets in `ℝ` (Hong--Liang--Shen,
`arXiv:2607.00372v1`): for every `n ≥ 3`, there exists `ε > 0` such that every measurable set
`A ⊆ ℝ` with Hausdorff dimension strictly greater than `2 / n - ε` admits real dilations
`t : Fin (n - 1) → ℝ` for which `A + ∑ i, t i • A` contains a nonempty open interval. -/
def LinearProjectionInteriorConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ∀ A : Set ℝ, MeasurableSet A → 2 / (n : ℝ) - ε < (dimH A).toReal →
      ∃ t : Fin (n - 1) → ℝ, ∃ a b : ℝ, a < b ∧
        Set.Ioo a b ⊆ A + ∑ i : Fin (n - 1), t i • A

/-- Definitional equality for `Papers.arxiv_2607_00372.LinearProjectionInteriorConjecture`. -/
theorem linearProjectionInteriorConjecture_def :
    LinearProjectionInteriorConjecture =
      (∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
        ∀ A : Set ℝ, MeasurableSet A → 2 / (n : ℝ) - ε < (dimH A).toReal →
          ∃ t : Fin (n - 1) → ℝ, ∃ a b : ℝ, a < b ∧
            Set.Ioo a b ⊆ A + ∑ i : Fin (n - 1), t i • A) :=
  rfl

@[simp, grind =]
theorem linearProjectionInteriorConjecture_iff :
    LinearProjectionInteriorConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
        ∀ A : Set ℝ, MeasurableSet A → 2 / (n : ℝ) - ε < (dimH A).toReal →
          ∃ t : Fin (n - 1) → ℝ, ∃ a b : ℝ, a < b ∧
            Set.Ioo a b ⊆ A + ∑ i : Fin (n - 1), t i • A :=
  Iff.rfl

/-- Equivalence between `Papers.arxiv_2607_00372.LinearProjectionInteriorConjecture` and its
`ℝ≥0∞`-valued Hausdorff dimension formulation; testing `A = ∅` forces `ε ≤ 2 / n`. -/
theorem linearProjectionInteriorConjecture_iff_ennreal :
    LinearProjectionInteriorConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 / (n : ℝ) ∧
        ∀ A : Set ℝ, MeasurableSet A → ENNReal.ofReal (2 / (n : ℝ) - ε) < dimH A →
          ∃ t : Fin (n - 1) → ℝ, ∃ a b : ℝ, a < b ∧
            Set.Ioo a b ⊆ A + ∑ i : Fin (n - 1), t i • A := by
  rw [linearProjectionInteriorConjecture_iff]
  refine forall₂_congr fun n hn ↦ ⟨?_, ?_⟩
  · rintro ⟨ε, hε, hA⟩
    have hε_le : ε ≤ 2 / (n : ℝ) := by
      by_contra! hgt
      have hempty_dim : 2 / (n : ℝ) - ε < (dimH (∅ : Set ℝ)).toReal := by
        simp [sub_neg.mpr hgt]
      rcases hA ∅ MeasurableSet.empty hempty_dim with ⟨t, a, b, hab, hsub⟩
      rw [Set.empty_add, Set.subset_empty_iff] at hsub
      exact (Set.nonempty_Ioo.mpr hab).ne_empty hsub
    refine ⟨ε, hε, hε_le, fun A hmeas hdim ↦ hA A hmeas ?_⟩
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (Real.dimH_ne_top A)).mpr hdim
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hε_le)] at hlt
  · rintro ⟨ε, hε, hε_le, hA⟩
    refine ⟨ε, hε, fun A hmeas hdim ↦ hA A hmeas ?_⟩
    have hpos : 0 < (dimH A).toReal := lt_of_le_of_lt (sub_nonneg.mpr hε_le) hdim
    rw [← ENNReal.ofReal_toReal (Real.dimH_ne_top A)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hdim

/-- Open conjecture on shifted-product projections in `ℝ` (Hong--Liang--Shen,
`arXiv:2607.00372v1`): for every `n ≥ 3`, there exists `ε > 0` such that every measurable set
`A ⊆ ℝ` with Hausdorff dimension strictly greater than `2 / n - ε` admits real shifts
`t : Fin n → ℝ` for which `∏ i, (t i +ᵥ A)` contains a nonempty open interval. -/
def ShiftedProductInteriorConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ∀ A : Set ℝ, MeasurableSet A → 2 / (n : ℝ) - ε < (dimH A).toReal →
      ∃ t : Fin n → ℝ, ∃ a b : ℝ, a < b ∧
        Set.Ioo a b ⊆ ∏ i : Fin n, (t i +ᵥ A)

/-- Definitional equality for `Papers.arxiv_2607_00372.ShiftedProductInteriorConjecture`. -/
theorem shiftedProductInteriorConjecture_def :
    ShiftedProductInteriorConjecture =
      (∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
        ∀ A : Set ℝ, MeasurableSet A → 2 / (n : ℝ) - ε < (dimH A).toReal →
          ∃ t : Fin n → ℝ, ∃ a b : ℝ, a < b ∧
            Set.Ioo a b ⊆ ∏ i : Fin n, (t i +ᵥ A)) :=
  rfl

@[simp, grind =]
theorem shiftedProductInteriorConjecture_iff :
    ShiftedProductInteriorConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
        ∀ A : Set ℝ, MeasurableSet A → 2 / (n : ℝ) - ε < (dimH A).toReal →
          ∃ t : Fin n → ℝ, ∃ a b : ℝ, a < b ∧
            Set.Ioo a b ⊆ ∏ i : Fin n, (t i +ᵥ A) :=
  Iff.rfl

/-- Equivalence between `Papers.arxiv_2607_00372.ShiftedProductInteriorConjecture` and its
`ℝ≥0∞`-valued Hausdorff dimension formulation; testing `A = ∅` forces `ε ≤ 2 / n`. -/
theorem shiftedProductInteriorConjecture_iff_ennreal :
    ShiftedProductInteriorConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 / (n : ℝ) ∧
        ∀ A : Set ℝ, MeasurableSet A → ENNReal.ofReal (2 / (n : ℝ) - ε) < dimH A →
          ∃ t : Fin n → ℝ, ∃ a b : ℝ, a < b ∧
            Set.Ioo a b ⊆ ∏ i : Fin n, (t i +ᵥ A) := by
  rw [shiftedProductInteriorConjecture_iff]
  refine forall₂_congr fun n hn ↦ ⟨?_, ?_⟩
  · rintro ⟨ε, hε, hA⟩
    have hε_le : ε ≤ 2 / (n : ℝ) := by
      by_contra! hgt
      have hempty_dim : 2 / (n : ℝ) - ε < (dimH (∅ : Set ℝ)).toReal := by
        simp [sub_neg.mpr hgt]
      rcases hA ∅ MeasurableSet.empty hempty_dim with ⟨t, a, b, hab, hsub⟩
      have hprod_empty : (∏ i : Fin n, (t i +ᵥ (∅ : Set ℝ))) = ∅ := by
        rw [prod_vadd_eq_image_pi (by omega : 1 ≤ n) t ∅, Set.image_eq_empty]
        ext x
        simp only [Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨⟨0, by omega⟩, not_false⟩
      rw [hprod_empty, Set.subset_empty_iff] at hsub
      exact (Set.nonempty_Ioo.mpr hab).ne_empty hsub
    refine ⟨ε, hε, hε_le, fun A hmeas hdim ↦ hA A hmeas ?_⟩
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (Real.dimH_ne_top A)).mpr hdim
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hε_le)] at hlt
  · rintro ⟨ε, hε, hε_le, hA⟩
    refine ⟨ε, hε, fun A hmeas hdim ↦ hA A hmeas ?_⟩
    have hpos : 0 < (dimH A).toReal := lt_of_le_of_lt (sub_nonneg.mpr hε_le) hdim
    rw [← ENNReal.ofReal_toReal (Real.dimH_ne_top A)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hdim

end Papers.arxiv_2607_00372
