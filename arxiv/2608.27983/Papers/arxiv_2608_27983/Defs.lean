module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Seress,
"On the number of $2$-dice games with prime power dice-size",
arXiv:2608.27983 (v1), https://arxiv.org/abs/2608.27983.
Original paper copyright (c) 2026 Daniel Seress, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Dice, $n$-Dice Games, and Generating Polynomials

This module formalizes the foundational definitions and generating-polynomial identities for
nonstandard dice and $n$-dice games from Daniel Seress,
*"On the number of $2$-dice games with prime power dice-size"* (`arXiv:2608.27983v1`), following
the framework of Gallian and Rusin (1979).

A die is modeled by a finite multiset of positive integer face labels, and an $n$-dice game with
dice-size $m$ is an $n$-tuple of dice each having $m$ labels (counted with multiplicity). Rolling
all $n$ dice produces a multiset of face sums of cardinality $m^n$; a game is *sum-standard* when
its multiset of sums coincides with that of the standard $n$-dice game whose dice carry the labels
$1, \dots, m$. Passing to integer generating polynomials $f(X) = \sum_{a \in D} X^a$ and shifted
generating polynomials $f(X) / X = \sum_{a \in D} X^{a - 1}$ translates the sum-standard condition
into polynomial product equations involving cyclotomic polynomials $\Phi_d(X)$ for $1 < d \mid m$.

## Main declarations

* `Combinatorics.Die`: a die modeled as a `Multiset ℕ` of positive integer face labels.
* `Combinatorics.Die.size`, `Combinatorics.Die.standard`, `Combinatorics.Die.IsStandard`: the face
  count of a die, the standard $m$-sided die with labels $1, \dots, m$, and the standardness
  predicate.
* `Combinatorics.DiceGame`: an $n$-dice game with dice-size $m$, modeled as `Fin n → Die` with
  uniform face count $m$.
* `Combinatorics.DiceGame.standard`, `Combinatorics.DiceGame.IsStandard`,
  `Combinatorics.DiceGame.ofPair`, `Combinatorics.DiceGame.twoEquiv`: the standard $n$-dice game,
  its standardness predicate, and the pair presentation of $2$-dice games.
* `Combinatorics.DiceGame.sumMultiset`, `Combinatorics.DiceGame.sumProb`,
  `Combinatorics.DiceGame.IsSumStandard`: the $m^n$-element multiset of face sums, the rational
  probability of rolling a given sum, and sum-standardness of an $n$-dice game.
* `Combinatorics.Die.poly`, `Combinatorics.Die.ofPoly`, `Combinatorics.Die.shiftedPoly`: the
  generating polynomial $\sum_{a \in D} X^a$, its partial inverse on nonnegative-coefficient
  integer polynomials with zero constant term, and the shifted polynomial
  $\sum_{a \in D} X^{a - 1}$.
* `Combinatorics.DiceGame.sum_map_X_pow_sumMultiset`,
  `Combinatorics.DiceGame.isSumStandard_iff_prod_poly_eq`,
  `Combinatorics.DiceGame.isSumStandard_two_iff_mul_poly_eq`,
  `Combinatorics.DiceGame.isSumStandard_two_iff_mul_shiftedPoly_eq`,
  `Combinatorics.DiceGame.mul_shiftedPoly_eq_prod_cyclotomic_sq`: equivalence between
  sum-standardness and generating-polynomial / cyclotomic product identities.
* `Combinatorics.Die.IsSolution`, `Combinatorics.finite_isSolution`,
  `Combinatorics.finite_nonstandard_isSolution`, `Combinatorics.nonstandardSolutionCount`:
  solutions of an $n$-dice game with dice-size $m$, finiteness of the solution set, and the count
  $S(n, m)$ of nonstandard solutions.
* `Combinatorics.sumStandardTwoGameEquivSolution`,
  `Combinatorics.nonstandardTwoGameEquivSolution`,
  `Combinatorics.nonstandardSolutionCount_two_eq_ncard_games`: canonical bijections identifying
  sum-standard (and nonstandard sum-standard) $2$-dice games of dice-size $m \ge 1$ with solutions
  via first-die projection.

## Source correspondence

* Definition 0.0.1 (`arXiv:2608.27983v1`, lines 36–44): `Combinatorics.Die`,
  `Combinatorics.Die.size`, `Combinatorics.Die.standard`, `Combinatorics.Die.IsStandard`,
  `Combinatorics.DiceGame`, `Combinatorics.DiceGame.standard`,
  `Combinatorics.DiceGame.IsStandard`.
* Problem statement and Definition 0.0.2 (`arXiv:2608.27983v1`, lines 45–51):
  `Combinatorics.DiceGame.sumMultiset`, `Combinatorics.DiceGame.sumProb`,
  `Combinatorics.DiceGame.IsSumStandard`, `Combinatorics.DiceGame.isSumStandard_iff_sumProb_eq`,
  `Combinatorics.Die.IsSolution`.
* Definition of $S(n, m)$ (`arXiv:2608.27983v1`, line 54):
  `Combinatorics.nonstandardSolutionCount`, `Combinatorics.finite_isSolution`,
  `Combinatorics.finite_nonstandard_isSolution`.
* Generating polynomials and cyclotomic factorization (`arXiv:2608.27983v1`, lines 56–68):
  `Combinatorics.Die.poly`, `Combinatorics.Die.ofPoly`, `Combinatorics.Die.poly_standard`,
  `Combinatorics.Die.shiftedPoly`, `Combinatorics.Die.shiftedPoly_standard`,
  `Combinatorics.Die.shiftedPoly_standard_eq_prod_cyclotomic`,
  `Combinatorics.DiceGame.sum_map_X_pow_sumMultiset`,
  `Combinatorics.DiceGame.isSumStandard_two_iff_mul_poly_eq`,
  `Combinatorics.DiceGame.isSumStandard_two_iff_mul_shiftedPoly_eq`,
  `Combinatorics.DiceGame.mul_shiftedPoly_eq_prod_cyclotomic_sq`,
  `Combinatorics.DiceGame.two_poly_pair_injective`,
  `Combinatorics.sumStandardTwoGameEquivSolution`,
  `Combinatorics.nonstandardTwoGameEquivSolution`,
  `Combinatorics.nonstandardSolutionCount_two_eq_ncard_games`.

## Formalization Notes

None.
-/

public section

namespace Combinatorics

/-! ### Dice and standard dice -/

/-- A die is a finite multiset of positive integer face labels (counting repetitions). -/
@[ext]
structure Die where
  /-- Multiset of positive integer labels appearing on the faces of the die. -/
  labels : Multiset ℕ
  /-- Every label on the die is a positive integer (`1 ≤ a`). -/
  pos_of_mem : ∀ a ∈ labels, 1 ≤ a

/-- Decidable equality on `Die`, inherited from equality of underlying label multisets. -/
instance instDecidableEqDie : DecidableEq Die :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.labels = D₂.labels) Die.ext_iff.symm

/-- The size of a die is the number of its face labels, counting repetitions. -/
def Die.size (D : Die) : ℕ :=
  D.labels.card

/-- Definitional unfolding of `Die.size`. -/
theorem Die.size_def (D : Die) : D.size = D.labels.card := by
  rfl

@[simp, grind =]
theorem Die.card_labels (D : Die) : D.labels.card = D.size := by
  rfl

/-- The standard die of size `m`, carrying one face labeled `i` for each `1 ≤ i ≤ m`. -/
def Die.standard (m : ℕ) : Die where
  labels := (Finset.Icc 1 m).val
  pos_of_mem _ ha := (Finset.mem_Icc.mp ha).1

/-- Definitional unfolding of `Die.standard`. -/
theorem Die.standard_def (m : ℕ) :
    Die.standard m = ⟨(Finset.Icc 1 m).val, fun _ ha ↦ (Finset.mem_Icc.mp ha).1⟩ := by
  rfl

@[simp, grind =]
theorem Die.labels_standard (m : ℕ) : (Die.standard m).labels = (Finset.Icc 1 m).val := by
  rfl

@[simp, grind =]
theorem Die.size_standard (m : ℕ) : (Die.standard m).size = m := by
  rw [Die.size_def, Die.labels_standard, ← Finset.card_def, Nat.card_Icc]
  omega

/-- A die `D` is standard if its labels are `1` through `D.size` without repetition. -/
def Die.IsStandard (D : Die) : Prop :=
  D = Die.standard D.size

/-- Definitional unfolding of `Die.IsStandard`. -/
theorem Die.isStandard_def (D : Die) : D.IsStandard = (D = Die.standard D.size) := by
  rfl

@[simp, grind =]
theorem Die.isStandard_iff {D : Die} : D.IsStandard ↔ D = Die.standard D.size := by
  rfl

/-- A die `D` of size `m` is standard if and only if `D = Die.standard m`. -/
theorem Die.isStandard_of_size_iff {D : Die} {m : ℕ} (hm : D.size = m) :
    D.IsStandard ↔ D = Die.standard m := by
  rw [Die.isStandard_iff, hm]

@[simp high]
theorem Die.isStandard_standard (m : ℕ) : (Die.standard m).IsStandard := by
  rw [Die.isStandard_iff, Die.size_standard]

/-! ### $n$-dice games -/

/-- An `n`-dice game with dice-size `m` consists of `n` dice each having size `m`. -/
@[ext]
structure DiceGame (n m : ℕ) where
  /-- Indexed family of `n` dice participating in the game. -/
  dice : Fin n → Die
  /-- Every die in the game has size `m`. -/
  size_dice : ∀ i : Fin n, (dice i).size = m

attribute [simp, grind =] DiceGame.size_dice

/-- Decidable equality on `DiceGame n m`, decided pointwise across `Fin n`. -/
instance instDecidableEqDiceGame {n m : ℕ} : DecidableEq (DiceGame n m) :=
  fun G₁ G₂ ↦ decidable_of_iff (G₁.dice = G₂.dice) DiceGame.ext_iff.symm

/-- The standard `n`-dice game with dice-size `m`, in which all `n` dice equal `Die.standard m`. -/
def DiceGame.standard (n m : ℕ) : DiceGame n m where
  dice _ := Die.standard m
  size_dice _ := Die.size_standard m

/-- Definitional unfolding of `DiceGame.standard`. -/
theorem DiceGame.standard_def (n m : ℕ) :
    DiceGame.standard n m = ⟨fun _ ↦ Die.standard m, fun _ ↦ Die.size_standard m⟩ := by
  rfl

@[simp, grind =]
theorem DiceGame.dice_standard (n m : ℕ) (i : Fin n) :
    (DiceGame.standard n m).dice i = Die.standard m := by
  rfl

/-- An `n`-dice game with dice-size `m` is standard if it equals `DiceGame.standard n m`. -/
def DiceGame.IsStandard {n m : ℕ} (G : DiceGame n m) : Prop :=
  G = DiceGame.standard n m

/-- Definitional unfolding of `DiceGame.IsStandard`. -/
theorem DiceGame.isStandard_def {n m : ℕ} (G : DiceGame n m) :
    G.IsStandard = (G = DiceGame.standard n m) := by
  rfl

@[simp, grind =]
theorem DiceGame.isStandard_iff {n m : ℕ} {G : DiceGame n m} :
    G.IsStandard ↔ ∀ i : Fin n, (G.dice i).IsStandard := by
  rw [DiceGame.isStandard_def, DiceGame.ext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [DiceGame.dice_standard, (Die.isStandard_of_size_iff (G.size_dice i)).symm]

@[simp high]
theorem DiceGame.isStandard_standard (n m : ℕ) : (DiceGame.standard n m).IsStandard := by
  rw [DiceGame.isStandard_def]

/-- Construct a `2`-dice game with dice-size `m` from an ordered pair of dice `(D₁, D₂)` of size
`m`. -/
def DiceGame.ofPair {m : ℕ} (D₁ D₂ : Die) (h₁ : D₁.size = m) (h₂ : D₂.size = m) : DiceGame 2 m where
  dice i := if i = 0 then D₁ else D₂
  size_dice := Fin.forall_fin_two.mpr ⟨h₁, h₂⟩

@[simp, grind =]
theorem DiceGame.ofPair_dice_zero {m : ℕ} (D₁ D₂ : Die) (h₁ : D₁.size = m) (h₂ : D₂.size = m) :
    (DiceGame.ofPair D₁ D₂ h₁ h₂).dice 0 = D₁ := by
  rfl

@[simp, grind =]
theorem DiceGame.ofPair_dice_one {m : ℕ} (D₁ D₂ : Die) (h₁ : D₁.size = m) (h₂ : D₂.size = m) :
    (DiceGame.ofPair D₁ D₂ h₁ h₂).dice 1 = D₂ := by
  rfl

/-- Canonical equivalence between `2`-dice games with dice-size `m` and ordered pairs of dice each
having size `m`. -/
def DiceGame.twoEquiv (m : ℕ) :
    DiceGame 2 m ≃ { p : Die × Die // p.1.size = m ∧ p.2.size = m } where
  toFun G := ⟨(G.dice 0, G.dice 1), G.size_dice 0, G.size_dice 1⟩
  invFun p := DiceGame.ofPair p.1.1 p.1.2 p.2.1 p.2.2
  left_inv _ := DiceGame.ext (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  right_inv _ := rfl

@[simp]
theorem DiceGame.twoEquiv_apply (m : ℕ) (G : DiceGame 2 m) :
    DiceGame.twoEquiv m G = ⟨(G.dice 0, G.dice 1), G.size_dice 0, G.size_dice 1⟩ := by
  rfl

@[simp]
theorem DiceGame.twoEquiv_symm_apply (m : ℕ)
    (p : { p : Die × Die // p.1.size = m ∧ p.2.size = m }) :
    (DiceGame.twoEquiv m).symm p = DiceGame.ofPair p.1.1 p.1.2 p.2.1 p.2.2 := by
  rfl

/-! ### Combinatorial sum distribution and sum-standard games -/

private lemma card_foldr_sumStep {m : ℕ} :
    ∀ {L : List (Multiset ℕ)}, (∀ M ∈ L, M.card = m) →
      (L.foldr (fun (M N : Multiset ℕ) ↦ (M.product N).map fun ab ↦ ab.1 + ab.2) {0}).card =
        m ^ L.length
  | [], _ => by simp
  | M :: L, hL => by
    have hM : M.card = m := hL M List.mem_cons_self
    have hrest : ∀ N ∈ L, N.card = m := fun N hN ↦ hL N (List.mem_cons_of_mem M hN)
    rw [List.foldr_cons, Multiset.card_map, show M.product _ = M ×ˢ _ from rfl,
      Multiset.card_product, hM, card_foldr_sumStep hrest, List.length_cons, pow_succ']

/-- Multiset of all `m ^ n` face sums obtained across outcomes of an `n`-dice game `G` with
dice-size `m`. -/
def DiceGame.sumMultiset {n m : ℕ} (G : DiceGame n m) : Multiset ℕ :=
  ((List.finRange n).map fun i ↦ (G.dice i).labels).foldr
    (fun M N ↦ (M.product N).map fun ab ↦ ab.1 + ab.2) {0}

/-- Definitional unfolding of `DiceGame.sumMultiset`. -/
theorem DiceGame.sumMultiset_def {n m : ℕ} (G : DiceGame n m) :
    G.sumMultiset =
      ((List.finRange n).map fun i ↦ (G.dice i).labels).foldr
        (fun M N ↦ (M.product N).map fun ab ↦ ab.1 + ab.2) {0} := by
  rfl

@[simp, grind =]
theorem DiceGame.card_sumMultiset {n m : ℕ} (G : DiceGame n m) :
    G.sumMultiset.card = m ^ n := by
  rw [DiceGame.sumMultiset_def, card_foldr_sumStep (m := m)]
  · rw [List.length_map, List.length_finRange]
  · rintro M hM
    rcases List.mem_map.mp hM with ⟨i, _, rfl⟩
    simp

/-- For a `2`-dice game `G`, `G.sumMultiset` is the pairwise sum multiset of the label multisets on
the first and second dice. -/
theorem DiceGame.sumMultiset_two {m : ℕ} (G : DiceGame 2 m) :
    G.sumMultiset = ((G.dice 0).labels.product (G.dice 1).labels).map (fun ab ↦ ab.1 + ab.2) := by
  have hfin2 : List.finRange 2 = [0, 1] := rfl
  have hunit (M : Multiset ℕ) : (M.product {0}).map (fun ab ↦ ab.1 + ab.2) = M := by
    rw [show M.product {0} = M ×ˢ (0 ::ₘ 0) from rfl, Multiset.product_cons,
      Multiset.product_zero, add_zero, Multiset.map_map]
    simp
  rw [DiceGame.sumMultiset_def, hfin2, List.map_cons, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_cons, List.foldr_nil, hunit]

/-- Rational probability `(G.sumMultiset.count s : ℚ) / (m : ℚ) ^ n` of obtaining sum `s` when
rolling all `n` dice of `G` uniformly and independently (for `1 ≤ m`). -/
def DiceGame.sumProb {n m : ℕ} (G : DiceGame n m) (s : ℕ) : ℚ :=
  (G.sumMultiset.count s : ℚ) / ((m : ℚ) ^ n)

/-- Definitional unfolding of `DiceGame.sumProb`. -/
theorem DiceGame.sumProb_def {n m : ℕ} (G : DiceGame n m) (s : ℕ) :
    G.sumProb s = (G.sumMultiset.count s : ℚ) / ((m : ℚ) ^ n) := by
  rfl

/-- An `n`-dice game with dice-size `m` is sum-standard if its multiset of sums coincides with that
of `DiceGame.standard n m`. -/
def DiceGame.IsSumStandard {n m : ℕ} (G : DiceGame n m) : Prop :=
  G.sumMultiset = (DiceGame.standard n m).sumMultiset

/-- Definitional unfolding of `DiceGame.IsSumStandard`. -/
theorem DiceGame.isSumStandard_def {n m : ℕ} (G : DiceGame n m) :
    G.IsSumStandard = (G.sumMultiset = (DiceGame.standard n m).sumMultiset) := by
  rfl

@[simp]
theorem DiceGame.isSumStandard_standard (n m : ℕ) : (DiceGame.standard n m).IsSumStandard := by
  rw [DiceGame.isSumStandard_def]

/-- When `1 ≤ m`, an `n`-dice game `G` with dice-size `m` is sum-standard if and only if every sum
`s : ℕ` has the same probability in `G` as in `DiceGame.standard n m`. -/
theorem DiceGame.isSumStandard_iff_sumProb_eq {n m : ℕ} (hm : 1 ≤ m) (G : DiceGame n m) :
    G.IsSumStandard ↔ ∀ s : ℕ, G.sumProb s = (DiceGame.standard n m).sumProb s := by
  have hm_ne : (m : ℚ) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  rw [DiceGame.isSumStandard_def, Multiset.ext]
  refine forall_congr' fun s ↦ ?_
  rw [DiceGame.sumProb_def, DiceGame.sumProb_def, div_left_inj₀ hm_ne, Nat.cast_inj]

/-! ### Generating polynomials and sum-product equations -/

private lemma coeff_sum_map_X_pow (M : Multiset ℕ) (k : ℕ) :
    ((M.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ a).sum).coeff k = (M.count k : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.coeff_add, Polynomial.coeff_X_pow, ih,
      Multiset.count_cons, Nat.cast_add]
    split_ifs <;> omega

private lemma sum_map_X_pow_injective :
    Function.Injective (fun M : Multiset ℕ ↦
      (M.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ a).sum) := by
  intro M₁ M₂ h
  rw [Multiset.ext]
  intro k
  have hk := congrArg (fun P : Polynomial ℤ ↦ P.coeff k) h
  rw [coeff_sum_map_X_pow, coeff_sum_map_X_pow, Nat.cast_inj] at hk
  exact hk

/-- Integer generating polynomial $\sum_{a \in D} X^a$ assigned to a die `D`. -/
noncomputable def Die.poly (D : Die) : Polynomial ℤ :=
  (D.labels.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ a).sum

/-- Definitional unfolding of `Die.poly`. -/
theorem Die.poly_def (D : Die) :
    D.poly = (D.labels.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ a).sum := by
  rfl

@[simp, grind =]
theorem Die.coeff_poly (D : Die) (k : ℕ) : D.poly.coeff k = (D.labels.count k : ℤ) :=
  coeff_sum_map_X_pow D.labels k

@[simp high, grind =]
theorem Die.coeff_poly_zero (D : Die) : D.poly.coeff 0 = 0 := by
  rw [Die.coeff_poly, Nat.cast_eq_zero, Multiset.count_eq_zero]
  intro h0
  have hpos := D.pos_of_mem 0 h0
  omega

/-- Because every face label on `D` is at least `1`, `X` divides `D.poly`. -/
theorem Die.X_dvd_poly (D : Die) : Polynomial.X ∣ D.poly :=
  Polynomial.X_dvd_iff.mpr D.coeff_poly_zero

/-- Every coefficient of `D.poly` is nonnegative. -/
theorem Die.coeff_poly_nonneg (D : Die) (k : ℕ) : 0 ≤ D.poly.coeff k := by
  rw [Die.coeff_poly]
  exact Int.natCast_nonneg _

@[simp, grind =]
theorem Die.eval_one_poly (D : Die) : D.poly.eval 1 = (D.size : ℤ) := by
  rw [Die.poly_def, ← Die.card_labels]
  induction D.labels using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, ih, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

/-- A die of size at least `1` has nonzero generating polynomial. -/
theorem Die.poly_ne_zero {D : Die} (h : 1 ≤ D.size) : D.poly ≠ 0 := by
  intro h0
  have heval := D.eval_one_poly
  rw [h0, Polynomial.eval_zero] at heval
  omega

/-- Two dice are equal if and only if their generating polynomials are equal; `Die.poly` is
injective. -/
theorem Die.poly_injective : Function.Injective Die.poly := by
  intro D₁ D₂ h
  exact Die.ext (sum_map_X_pow_injective h)

private lemma exists_die_poly_eq {P : Polynomial ℤ} (hnonneg : ∀ k : ℕ, 0 ≤ P.coeff k)
    (h0 : P.coeff 0 = 0) : ∃ D : Die, D.poly = P := by
  refine ⟨⟨P.support.val.bind fun k ↦ Multiset.replicate (P.coeff k).toNat k, ?_⟩, ?_⟩
  · intro a ha
    rcases Multiset.mem_bind.mp ha with ⟨k, hk, ha_rep⟩
    rw [(Multiset.mem_replicate.mp ha_rep).2]
    have hk_ne : k ≠ 0 := by
      intro rfl
      exact Polynomial.mem_support_iff.mp hk h0
    omega
  · ext m
    rw [Die.coeff_poly, Multiset.count_bind]
    change ((∑ k ∈ P.support, (Multiset.replicate (P.coeff k).toNat k).count m : ℕ) : ℤ) =
      P.coeff m
    simp_rw [Multiset.count_replicate]
    by_cases hm : m ∈ P.support
    · simp only [Finset.sum_ite_eq', hm, ↓reduceIte, Int.toNat_of_nonneg (hnonneg m)]
    · simp only [Finset.sum_ite_eq', hm, ↓reduceIte, Nat.cast_zero,
        Polynomial.notMem_support_iff.mp hm]

/-- Construct the unique die whose generating polynomial is `P`, given that `P` has nonnegative
coefficients and zero constant term. -/
noncomputable def Die.ofPoly (P : Polynomial ℤ) (hnonneg : ∀ k : ℕ, 0 ≤ P.coeff k)
    (h0 : P.coeff 0 = 0) : Die :=
  (exists_die_poly_eq hnonneg h0).choose

@[simp]
theorem Die.poly_ofPoly (P : Polynomial ℤ) (hnonneg : ∀ k : ℕ, 0 ≤ P.coeff k)
    (h0 : P.coeff 0 = 0) : (Die.ofPoly P hnonneg h0).poly = P :=
  (exists_die_poly_eq hnonneg h0).choose_spec

@[simp]
theorem Die.size_ofPoly (P : Polynomial ℤ) (hnonneg : ∀ k : ℕ, 0 ≤ P.coeff k)
    (h0 : P.coeff 0 = 0) : (Die.ofPoly P hnonneg h0).size = (P.eval 1).toNat := by
  have heval := (Die.ofPoly P hnonneg h0).eval_one_poly
  rw [Die.poly_ofPoly] at heval
  rw [heval, Int.toNat_natCast]

/-- An integer polynomial `P` is the generating polynomial of some die if and only if all of its
coefficients are nonnegative and its constant term vanishes. -/
theorem Die.mem_range_poly_iff (P : Polynomial ℤ) :
    (∃ D : Die, D.poly = P) ↔ (∀ k : ℕ, 0 ≤ P.coeff k) ∧ P.coeff 0 = 0 :=
  ⟨fun ⟨D, hD⟩ ↦ hD ▸ ⟨D.coeff_poly_nonneg, D.coeff_poly_zero⟩,
    fun ⟨hnonneg, h0⟩ ↦ ⟨Die.ofPoly P hnonneg h0, Die.poly_ofPoly P hnonneg h0⟩⟩

/-- The generating polynomial of the standard die of size `m` is $\sum_{i=1}^m X^i$. -/
theorem Die.poly_standard (m : ℕ) :
    (Die.standard m).poly = ∑ i ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℤ) ^ i := by
  rfl

/-- Shifted generating polynomial $\sum_{a \in D} X^{a - 1} = D.\mathrm{poly} / X$ of a die `D`. -/
noncomputable def Die.shiftedPoly (D : Die) : Polynomial ℤ :=
  (D.labels.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ (a - 1)).sum

/-- Definitional unfolding of `Die.shiftedPoly`. -/
theorem Die.shiftedPoly_def (D : Die) :
    D.shiftedPoly = (D.labels.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ (a - 1)).sum := by
  rfl

@[simp, grind =]
theorem Die.X_mul_shiftedPoly (D : Die) : Polynomial.X * D.shiftedPoly = D.poly := by
  rw [Die.shiftedPoly_def, Die.poly_def, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  have hpos : 1 ≤ a := D.pos_of_mem a ha
  rw [← pow_succ', Nat.sub_add_cancel hpos]

@[simp, grind =]
theorem Die.eval_one_shiftedPoly (D : Die) : D.shiftedPoly.eval 1 = (D.size : ℤ) := by
  have h := D.eval_one_poly
  rw [← D.X_mul_shiftedPoly, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at h
  exact h

/-- Every coefficient of `D.shiftedPoly` is nonnegative. -/
theorem Die.coeff_shiftedPoly_nonneg (D : Die) (k : ℕ) : 0 ≤ D.shiftedPoly.coeff k := by
  rw [← Polynomial.coeff_X_mul, D.X_mul_shiftedPoly]
  exact D.coeff_poly_nonneg (k + 1)

/-- The shifted generating polynomial map `Die.shiftedPoly` is injective. -/
theorem Die.shiftedPoly_injective : Function.Injective Die.shiftedPoly := by
  intro D₁ D₂ h
  apply Die.poly_injective
  rw [← D₁.X_mul_shiftedPoly, ← D₂.X_mul_shiftedPoly, h]

/-- The shifted generating polynomial of `Die.standard m` is the geometric sum
$\sum_{i=0}^{m-1} X^i$. -/
theorem Die.shiftedPoly_standard (m : ℕ) :
    (Die.standard m).shiftedPoly = ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ i := by
  change ∑ a ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℤ) ^ (a - 1) =
    ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ i
  refine Finset.sum_nbij' (fun a ↦ a - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_range]
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    omega
  · intro _ _
    omega

/-- When `1 ≤ m`, the shifted generating polynomial of `Die.standard m` factors as the product of
cyclotomic polynomials $\prod_{1 < d \mid m} \Phi_d(X)$. -/
theorem Die.shiftedPoly_standard_eq_prod_cyclotomic {m : ℕ} (hm : 1 ≤ m) :
    (Die.standard m).shiftedPoly = ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
  rw [Die.shiftedPoly_standard, ← Polynomial.prod_cyclotomic_eq_geom_sum hm ℤ]

private lemma sum_map_X_pow_product (M N : Multiset ℕ) :
    (((M.product N).map fun ab ↦ ab.1 + ab.2).map fun s ↦ (Polynomial.X : Polynomial ℤ) ^ s).sum =
      (M.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ a).sum *
        (N.map fun b ↦ (Polynomial.X : Polynomial ℤ) ^ b).sum := by
  rw [show M.product N = M ×ˢ N from rfl, Multiset.map_map]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons,
      Multiset.sum_cons, add_mul, Multiset.map_map]
    congr 1
    simp_rw [Function.comp_def, pow_add]
    rw [Multiset.sum_map_mul_left]

private lemma sum_map_X_pow_foldr (L : List (Multiset ℕ)) :
    ((L.foldr (fun (M N : Multiset ℕ) ↦ (M.product N).map fun ab ↦ ab.1 + ab.2) {0}).map
        fun s ↦ (Polynomial.X : Polynomial ℤ) ^ s).sum =
      (L.map fun M ↦ (M.map fun a ↦ (Polynomial.X : Polynomial ℤ) ^ a).sum).prod := by
  induction L with
  | nil => simp
  | cons M L ih =>
    rw [List.foldr_cons, sum_map_X_pow_product, ih, List.map_cons, List.prod_cons]

/-- The generating polynomial of the sum multiset of an `n`-dice game `G` equals the product of the
generating polynomials of its `n` dice. -/
theorem DiceGame.sum_map_X_pow_sumMultiset {n m : ℕ} (G : DiceGame n m) :
    (G.sumMultiset.map fun s ↦ (Polynomial.X : Polynomial ℤ) ^ s).sum =
      ∏ i : Fin n, (G.dice i).poly := by
  rw [DiceGame.sumMultiset_def, sum_map_X_pow_foldr, List.map_map, Fin.prod_univ_def]
  rfl

/-- An `n`-dice game `G` with dice-size `m` is sum-standard if and only if the product of the
generating polynomials of its dice equals `(Die.standard m).poly ^ n`. -/
theorem DiceGame.isSumStandard_iff_prod_poly_eq {n m : ℕ} (G : DiceGame n m) :
    G.IsSumStandard ↔ ∏ i : Fin n, (G.dice i).poly = (Die.standard m).poly ^ n := by
  rw [DiceGame.isSumStandard_def, ← sum_map_X_pow_injective.eq_iff,
    G.sum_map_X_pow_sumMultiset, (DiceGame.standard n m).sum_map_X_pow_sumMultiset]
  simp

/-- A `2`-dice game `G` with dice-size `m` is sum-standard if and only if the product of its two
dice polynomials equals `(Die.standard m).poly ^ 2`. -/
theorem DiceGame.isSumStandard_two_iff_mul_poly_eq {m : ℕ} (G : DiceGame 2 m) :
    G.IsSumStandard ↔ (G.dice 0).poly * (G.dice 1).poly = (Die.standard m).poly ^ 2 := by
  rw [G.isSumStandard_iff_prod_poly_eq, Fin.prod_univ_two]

/-- A `2`-dice game `G` with dice-size `m` is sum-standard if and only if the product of its two
shifted dice polynomials equals `(Die.standard m).shiftedPoly ^ 2`. -/
theorem DiceGame.isSumStandard_two_iff_mul_shiftedPoly_eq {m : ℕ} (G : DiceGame 2 m) :
    G.IsSumStandard ↔
      (G.dice 0).shiftedPoly * (G.dice 1).shiftedPoly = (Die.standard m).shiftedPoly ^ 2 := by
  have hX2 : (Polynomial.X : Polynomial ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hL : (Polynomial.X : Polynomial ℤ) ^ 2 * ((G.dice 0).shiftedPoly * (G.dice 1).shiftedPoly) =
      (G.dice 0).poly * (G.dice 1).poly := by
    calc
      (Polynomial.X : Polynomial ℤ) ^ 2 * ((G.dice 0).shiftedPoly * (G.dice 1).shiftedPoly) =
          (Polynomial.X * (G.dice 0).shiftedPoly) * (Polynomial.X * (G.dice 1).shiftedPoly) := by
        ring
      _ = (G.dice 0).poly * (G.dice 1).poly := by simp
  have hR : (Polynomial.X : Polynomial ℤ) ^ 2 * (Die.standard m).shiftedPoly ^ 2 =
      (Die.standard m).poly ^ 2 := by
    calc
      (Polynomial.X : Polynomial ℤ) ^ 2 * (Die.standard m).shiftedPoly ^ 2 =
          (Polynomial.X * (Die.standard m).shiftedPoly) ^ 2 := by ring
      _ = (Die.standard m).poly ^ 2 := by simp
  rw [G.isSumStandard_two_iff_mul_poly_eq, ← hL, ← hR, mul_right_inj' hX2]

/-- In a sum-standard `2`-dice game `G` with dice-size `1 ≤ m`, the product of the shifted dice
polynomials equals $\prod_{1 < d \mid m} \Phi_d(X)^2$. -/
theorem DiceGame.mul_shiftedPoly_eq_prod_cyclotomic_sq {m : ℕ} (hm : 1 ≤ m) {G : DiceGame 2 m}
    (hG : G.IsSumStandard) :
    (G.dice 0).shiftedPoly * (G.dice 1).shiftedPoly =
      ∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d ℤ) ^ 2 := by
  rw [G.isSumStandard_two_iff_mul_shiftedPoly_eq.mp hG,
    Die.shiftedPoly_standard_eq_prod_cyclotomic hm, Finset.prod_pow]

/-- A `2`-dice game with dice-size `m` is uniquely determined by the ordered pair of generating
polynomials of its two dice. -/
theorem DiceGame.two_poly_pair_injective (m : ℕ) :
    Function.Injective (fun G : DiceGame 2 m ↦ ((G.dice 0).poly, (G.dice 1).poly)) := by
  intro G₁ G₂ h
  rcases Prod.mk.inj h with ⟨h0, h1⟩
  exact DiceGame.ext
    (funext (Fin.forall_fin_two.mpr ⟨Die.poly_injective h0, Die.poly_injective h1⟩))

/-! ### Solutions of $n$-dice games, finiteness, and $S(n, m)$ -/

/-- A die `D` is a solution of an `n`-dice game with dice-size `m` if `D` appears as one of the `n`
dice in some sum-standard `n`-dice game with dice-size `m`. -/
def Die.IsSolution (D : Die) (n m : ℕ) : Prop :=
  ∃ G : DiceGame n m, G.IsSumStandard ∧ ∃ i : Fin n, G.dice i = D

/-- Definitional unfolding of `Die.IsSolution`. -/
theorem Die.isSolution_def (D : Die) (n m : ℕ) :
    D.IsSolution n m = (∃ G : DiceGame n m, G.IsSumStandard ∧ ∃ i : Fin n, G.dice i = D) := by
  rfl

/-- Every solution of an `n`-dice game with dice-size `m` has size `m`. -/
theorem Die.size_eq_of_isSolution {D : Die} {n m : ℕ} (h : D.IsSolution n m) : D.size = m := by
  rcases h with ⟨G, _, i, rfl⟩
  exact G.size_dice i

/-- Whenever `1 ≤ n`, the standard die `Die.standard m` is a solution of an `n`-dice game with
dice-size `m`. -/
theorem Die.isSolution_standard {n m : ℕ} (hn : 1 ≤ n) : (Die.standard m).IsSolution n m :=
  ⟨DiceGame.standard n m, DiceGame.isSumStandard_standard n m, ⟨0, hn⟩, rfl⟩

/-- The set of all solutions of an `n`-dice game with dice-size `m` is finite. -/
theorem finite_isSolution (n m : ℕ) : { D : Die | D.IsSolution n m }.Finite := by
  let B : ℕ := ((Die.standard m).poly ^ n).natDegree
  have hbound : ∀ D ∈ { D : Die | D.IsSolution n m },
      D.labels.card = m ∧ ∀ a ∈ D.labels, a ≤ B := by
    intro D hD
    have hsize : D.labels.card = m := D.card_labels.trans (D.size_eq_of_isSolution hD)
    refine ⟨hsize, fun a ha ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd ha (Multiset.card_eq_zero.mp hsize ▸ Multiset.notMem_zero a)
    · rcases hD with ⟨G, hG, i, rfl⟩
      have hstd_ne : (Die.standard m).poly ^ n ≠ 0 :=
        pow_ne_zero n (Die.poly_ne_zero (by rw [Die.size_standard]; exact hm))
      have hdvd : (G.dice i).poly ∣ (Die.standard m).poly ^ n := by
        rw [← G.isSumStandard_iff_prod_poly_eq.mp hG]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rcases hdvd with ⟨Q, hQ⟩
      have hP_ne : (G.dice i).poly ≠ 0 := left_ne_zero_of_mul (hQ ▸ hstd_ne)
      have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hstd_ne)
      have hdeg : (G.dice i).poly.natDegree ≤ B := by
        have hmul := Polynomial.natDegree_mul hP_ne hQ_ne
        change ((Die.standard m).poly ^ n).natDegree ≥ _
        rw [hQ, hmul]
        omega
      have hcoeff : (G.dice i).poly.coeff a ≠ 0 := by
        rw [Die.coeff_poly, Nat.cast_ne_zero]
        exact (Multiset.count_pos.mpr ha).ne'
      exact (Polynomial.le_natDegree_of_ne_zero hcoeff).trans hdeg
  refine Set.Finite.of_injOn
    (f := fun D : Die ↦ fun k : Fin (B + 1) ↦
      (⟨min (D.labels.count k.1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)))
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) ?_ Set.finite_univ
  intro D₁ hD₁ D₂ hD₂ hfeq
  ext1
  rw [Multiset.ext]
  intro a
  by_cases ha : a ≤ B
  · have hk := congrFun hfeq ⟨a, Nat.lt_succ_of_le ha⟩
    have hle₁ : D₁.labels.count a ≤ m := (Multiset.count_le_card a _).trans (hbound D₁ hD₁).1.le
    have hle₂ : D₂.labels.count a ≤ m := (Multiset.count_le_card a _).trans (hbound D₂ hD₂).1.le
    simpa [Nat.min_eq_left hle₁, Nat.min_eq_left hle₂] using congrArg Fin.val hk
  · have hnot₁ : a ∉ D₁.labels := fun hm₁ ↦ ha ((hbound D₁ hD₁).2 a hm₁)
    have hnot₂ : a ∉ D₂.labels := fun hm₂ ↦ ha ((hbound D₂ hD₂).2 a hm₂)
    rw [Multiset.count_eq_zero_of_notMem hnot₁, Multiset.count_eq_zero_of_notMem hnot₂]

/-- The set of all nonstandard solutions of an `n`-dice game with dice-size `m` is finite. -/
theorem finite_nonstandard_isSolution (n m : ℕ) :
    { D : Die | D.IsSolution n m ∧ ¬ D.IsStandard }.Finite :=
  (finite_isSolution n m).subset fun _ h ↦ h.1

/-- Number $S(n, m)$ of nonstandard solutions of an `n`-dice game with dice-size `m`. -/
noncomputable def nonstandardSolutionCount (n m : ℕ) : ℕ :=
  { D : Die | D.IsSolution n m ∧ ¬ D.IsStandard }.ncard

/-- Definitional unfolding of `nonstandardSolutionCount`. -/
theorem nonstandardSolutionCount_def (n m : ℕ) :
    nonstandardSolutionCount n m = { D : Die | D.IsSolution n m ∧ ¬ D.IsStandard }.ncard := by
  rfl

private lemma sumStandardTwo_eq_of_dice_zero_eq {m : ℕ} (hm : 1 ≤ m) {G₁ G₂ : DiceGame 2 m}
    (hG₁ : G₁.IsSumStandard) (hG₂ : G₂.IsSumStandard) (h0 : G₁.dice 0 = G₂.dice 0) :
    G₁ = G₂ := by
  have hp0 : (G₁.dice 0).poly ≠ 0 := Die.poly_ne_zero (by simpa using hm)
  have hmul : (G₁.dice 0).poly * (G₁.dice 1).poly = (G₁.dice 0).poly * (G₂.dice 1).poly := by
    rw [G₁.isSumStandard_two_iff_mul_poly_eq.mp hG₁, h0,
      G₂.isSumStandard_two_iff_mul_poly_eq.mp hG₂]
  have h1 : G₁.dice 1 = G₂.dice 1 := Die.poly_injective (mul_left_cancel₀ hp0 hmul)
  exact DiceGame.ext (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))

private lemma sumStandardTwo_swap {m : ℕ} {G : DiceGame 2 m} (hG : G.IsSumStandard) :
    (DiceGame.ofPair (G.dice 1) (G.dice 0) (G.size_dice 1) (G.size_dice 0)).IsSumStandard := by
  rw [DiceGame.isSumStandard_two_iff_mul_poly_eq, DiceGame.ofPair_dice_zero,
    DiceGame.ofPair_dice_one, mul_comm]
  exact G.isSumStandard_two_iff_mul_poly_eq.mp hG

private lemma sumStandardTwo_isStandard_iff_dice_zero {m : ℕ} (hm : 1 ≤ m) {G : DiceGame 2 m}
    (hG : G.IsSumStandard) : G.IsStandard ↔ (G.dice 0).IsStandard := by
  refine ⟨fun h ↦ (DiceGame.isStandard_iff.mp h) 0, fun h0 ↦ ?_⟩
  have hd0 : G.dice 0 = (DiceGame.standard 2 m).dice 0 :=
    (Die.isStandard_of_size_iff (G.size_dice 0)).mp h0
  exact sumStandardTwo_eq_of_dice_zero_eq hm hG (DiceGame.isSumStandard_standard 2 m) hd0

/-- When `1 ≤ m`, projecting a sum-standard `2`-dice game to its first die yields a bijection onto
all solutions of a `2`-dice game with dice-size `m`. -/
noncomputable def sumStandardTwoGameEquivSolution {m : ℕ} (hm : 1 ≤ m) :
    { G : DiceGame 2 m // G.IsSumStandard } ≃ { D : Die // D.IsSolution 2 m } :=
  Equiv.ofBijective (fun G ↦ ⟨G.1.dice 0, ⟨G.1, G.2, 0, rfl⟩⟩)
    ⟨fun G₁ G₂ h ↦ Subtype.ext (sumStandardTwo_eq_of_dice_zero_eq hm G₁.2 G₂.2 (Subtype.mk.inj h)),
      fun ⟨D, G, hG, i, hi⟩ ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact ⟨⟨G, hG⟩, Subtype.ext hi⟩
        · rw [Fin.eq_zero j] at hi
          exact ⟨⟨DiceGame.ofPair (G.dice 1) (G.dice 0) (G.size_dice 1) (G.size_dice 0),
            sumStandardTwo_swap hG⟩, Subtype.ext hi⟩⟩

@[simp]
theorem sumStandardTwoGameEquivSolution_apply {m : ℕ} (hm : 1 ≤ m)
    (G : { G : DiceGame 2 m // G.IsSumStandard }) :
    (sumStandardTwoGameEquivSolution hm G : Die) = G.1.dice 0 := by
  rfl

/-- When `1 ≤ m`, projecting a nonstandard sum-standard `2`-dice game to its first die yields a
bijection onto all nonstandard solutions of a `2`-dice game with dice-size `m`. -/
noncomputable def nonstandardTwoGameEquivSolution {m : ℕ} (hm : 1 ≤ m) :
    { G : DiceGame 2 m // G.IsSumStandard ∧ ¬ G.IsStandard } ≃
      { D : Die // D.IsSolution 2 m ∧ ¬ D.IsStandard } :=
  Equiv.ofBijective
    (fun G ↦ ⟨G.1.dice 0, ⟨G.1, G.2.1, 0, rfl⟩,
      fun h0 ↦ G.2.2 ((sumStandardTwo_isStandard_iff_dice_zero hm G.2.1).mpr h0)⟩)
    ⟨fun G₁ G₂ h ↦
      Subtype.ext (sumStandardTwo_eq_of_dice_zero_eq hm G₁.2.1 G₂.2.1 (Subtype.mk.inj h)),
      fun ⟨D, hsol, hns⟩ ↦ by
        obtain ⟨⟨G, hG⟩, hGD⟩ := (sumStandardTwoGameEquivSolution hm).surjective ⟨D, hsol⟩
        have hG0 : G.dice 0 = D := Subtype.mk.inj hGD
        refine ⟨⟨G, hG, fun hstd ↦ hns (hG0 ▸ (DiceGame.isStandard_iff.mp hstd) 0)⟩,
          Subtype.ext hG0⟩⟩

@[simp]
theorem nonstandardTwoGameEquivSolution_apply {m : ℕ} (hm : 1 ≤ m)
    (G : { G : DiceGame 2 m // G.IsSumStandard ∧ ¬ G.IsStandard }) :
    (nonstandardTwoGameEquivSolution hm G : Die) = G.1.dice 0 := by
  rfl

/-- When `1 ≤ m`, the number $S(2, m)$ of nonstandard solutions of a `2`-dice game with dice-size
`m` equals the number of nonstandard sum-standard `2`-dice games with dice-size `m`. -/
theorem nonstandardSolutionCount_two_eq_ncard_games {m : ℕ} (hm : 1 ≤ m) :
    nonstandardSolutionCount 2 m =
      { G : DiceGame 2 m | G.IsSumStandard ∧ ¬ G.IsStandard }.ncard :=
  Nat.card_congr (nonstandardTwoGameEquivSolution hm).symm

end Combinatorics
