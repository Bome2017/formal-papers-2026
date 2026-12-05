/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Semigroup.PermutationMatching

/-!
# Crossed Squares, Balanced Weightings, and Permutation Matchings on Regular $\mathcal{D}$-Classes

Formalization of Sections 1–2 of Peter M. Higgins, *Balanced weightings and permutation matchings
applied to the monoid of order-preserving mappings* (`main.tex`,
lines 38–258), building on `PaperLib.Combinatorics.Network.BalancedWeighting` and
`PaperLib.GroupTheory.Semigroup.PermutationMatching`.

## Main declarations

* **Crossed squares and balanced weightings**:
  `Semigroup.BalancedMatching.crossedSquare_symm`,
  `Semigroup.BalancedMatching.crossedSquare_iff_mem_col_row`,
  `Semigroup.BalancedMatching.balancedWeighting_card_mul_eq`,
  `Semigroup.BalancedMatching.balancedWeighting_transpose_iff`.
* **Birkhoff's theorem and crossed-square matchings**:
  `Semigroup.BalancedMatching.birkhoff_theorem`,
  `Semigroup.BalancedMatching.exists_perm_of_doublyStochastic_support`,
  `Semigroup.BalancedMatching.exists_perm_crossedSquare_of_balancedWeighting`,
  `Semigroup.BalancedMatching.isBalancedWeighting_fiberWeight_of_perm_crossedSquare`,
  `Semigroup.BalancedMatching.balancedWeighting_of_perm_crossedSquare`,
  `Semigroup.BalancedMatching.hasBalancedWeighting_iff_exists_perm_crossedSquare`,
  `Semigroup.BalancedMatching.fiberWeight_row_balanced_of_crossedSquare`.
* **Combinatorial $\mathcal{D}$-classes and principal-factor assembly**:
  `Semigroup.BalancedMatching.dClassIdemRel_iff_isIdempotentElem_of_combinatorial`,
  `Semigroup.BalancedMatching.isSemigroupInverse_iff_crossedSquare_of_combinatorial`,
  `Semigroup.BalancedMatching.isRegularDClass_of_hasPermutationMatchingOn`,
  `Semigroup.BalancedMatching.isRegularDClass_of_hasBalancedWeighting`,
  `Semigroup.BalancedMatching.theoremA`,
  `Semigroup.BalancedMatching.theoremA_of_finite`,
  `Semigroup.BalancedMatching.theoremA_regular_factor`,
  `Semigroup.BalancedMatching.hasPermutationMatching_principalFactorHQuot_iff_balancedWeighting`,
  `Semigroup.BalancedMatching.cor_assemble`,
  `Semigroup.BalancedMatching.cor_assemble_of_finite`,
  `Semigroup.BalancedMatching.cor_assemble_principalFactor`.
* **Flow normalization and Hall-type numerical criterion**:
  `Semigroup.BalancedMatching.balancedWeighting_normalize`,
  `Semigroup.BalancedMatching.exists_flow_weightingCap_iff_exists_normalized_balancedWeighting`,
  `Semigroup.BalancedMatching.exists_flow_weightingCap_iff_hasBalancedWeighting`,
  `Semigroup.BalancedMatching.thm_criterion`.
* **Seven-element $0$-rectangular band counterexample**:
  `Semigroup.BalancedMatching.exFail_rows_and_cols_nonempty`,
  `Semigroup.BalancedMatching.exFail_crossedSquare_isolated`,
  `Semigroup.BalancedMatching.exFail_crossedSquare_nonempty`,
  `Semigroup.BalancedMatching.exFail_hall_violation`,
  `Semigroup.BalancedMatching.exFail_no_balancedWeighting_no_matching`.

## Source correspondence

Anchored to `main.tex` (lines 38–258):

* Lines 48–50 (idempotent characterization of the structure matrix):
  `dClassIdemRel_iff_isIdempotentElem_of_combinatorial`.
* Lines 55–57 (transpose symmetry of balanced weightings):
  `balancedWeighting_transpose_iff`.
* `\label{theoremA}` (lines 61–63, proof lines 165–172):
  `isSemigroupInverse_iff_crossedSquare_of_combinatorial`, `theoremA`, `theoremA_of_finite`,
  `theoremA_regular_factor` (note: `theoremA` and `theoremA_of_finite` omit the paper's
  `IsRegularDClass a` hypothesis because it is unnecessary for the biconditional and is
  automatically implied by either side, as recorded in `isRegularDClass_of_hasPermutationMatchingOn`
  and `isRegularDClass_of_hasBalancedWeighting`).
* `\label{def:crossed}` and lines 97–99:
  `crossedSquare_symm`, `crossedSquare_iff_mem_col_row`.
* `\label{def:weighting}` and line 108:
  `balancedWeighting_card_mul_eq`.
* `\label{thm:birkhoff}` (lines 112–114):
  `birkhoff_theorem`.
* `\label{lem:support}` (lines 116–122):
  `exists_perm_of_doublyStochastic_support`.
* `\label{prop:crossed}` (lines 124–138):
  `exists_perm_crossedSquare_of_balancedWeighting`.
* `\label{prop:converse}` (lines 140–158):
  `isBalancedWeighting_fiberWeight_of_perm_crossedSquare`,
  `balancedWeighting_of_perm_crossedSquare`,
  `hasBalancedWeighting_iff_exists_perm_crossedSquare`.
* Lines 160–163 (row/column asymmetry of fiber weights):
  `fiberWeight_row_balanced_of_crossedSquare`.
* `\label{cor:assemble}` (lines 174–182):
  `hasPermutationMatching_principalFactorHQuot_iff_balancedWeighting`, `cor_assemble`,
  `cor_assemble_of_finite`, `cor_assemble_principalFactor`.
* `\label{thm:criterion}` (lines 191–249):
  `balancedWeighting_normalize`,
  `exists_flow_weightingCap_iff_exists_normalized_balancedWeighting`,
  `exists_flow_weightingCap_iff_hasBalancedWeighting`, `thm_criterion`.
* `\label{ex:fail}` (lines 251–257):
  `exFail_rows_and_cols_nonempty`, `exFail_crossedSquare_isolated`,
  `exFail_crossedSquare_nonempty`, `exFail_hall_violation`,
  `exFail_no_balancedWeighting_no_matching`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Semigroup.BalancedMatching

/-! ### 1. Crossed Squares, Neighborhoods, and Balanced Weightings -/

section CrossedSquaresAndWeightings

/-- Symmetry of the crossed-square relation `Relation.crossedSquare R`: if `(u, v)` belongs to
the crossed square of `R`, then `(v, u)` does as well. -/
theorem crossedSquare_symm {P Q : Type*} {R : P → Q → Prop} {u v : P × Q}
    (h : Relation.crossedSquare R u v) : Relation.crossedSquare R v u :=
  Relation.crossedSquare_symm h

/-- The elements of `P × Q` related to `(A, B)` in `Relation.crossedSquare R` are precisely the
Cartesian product `{C : P | R C B} ×ˢ {D : Q | R A D}` of the `B`-column neighborhood in `P` and
the `A`-row neighborhood in `Q`. -/
theorem crossedSquare_iff_mem_col_row {P Q : Type*} {R : P → Q → Prop}
    (A : P) (B : Q) (v : P × Q) :
    Relation.crossedSquare R (A, B) v ↔
      v ∈ ({C : P | R C B} ×ˢ {D : Q | R A D} : Set (P × Q)) := by
  rw [Relation.crossedSquare_iff, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_ofPred_eq, and_comm]

/-- Double-counting identity for any balanced weighting `w` of `R : P → Q → Prop` with marginal
constants `(a, b)`: `a * |P| = b * |Q|`. -/
theorem balancedWeighting_card_mul_eq {P Q : Type*} [Fintype P] [Fintype Q]
    {R : P → Q → Prop} {a b : ℝ} {w : P → Q → ℝ}
    (hw : Relation.IsBalancedWeighting R a b w) :
    a * Fintype.card P = b * Fintype.card Q :=
  hw.card_mul_eq

/-- A function `w : P → Q → ℝ` is a balanced weighting of `R` with constants `(a, b)` if and only
if its transpose `flip w` is a balanced weighting of `flip R` with constants `(b, a)`. -/
theorem balancedWeighting_transpose_iff {P Q : Type*} [Fintype P] [Fintype Q]
    (R : P → Q → Prop) (a b : ℝ) (w : P → Q → ℝ) :
    Relation.IsBalancedWeighting R a b w ↔
      Relation.IsBalancedWeighting (flip R) b a (flip w) :=
  (Relation.isBalancedWeighting_flip_iff R a b w).symm

end CrossedSquaresAndWeightings

/-! ### 2. Birkhoff's Theorem and Crossed-Square Matchings -/

section BirkhoffAndCrossedSquare

/-- Every real doubly stochastic matrix `M ∈ doublyStochastic ℝ V` is a finite convex
combination `∑ σ ∈ s, c σ • σ.permMatrix ℝ = M` of permutation matrices with strictly positive
coefficients `0 < c σ` for all `σ ∈ s` and `∑ σ ∈ s, c σ = 1`. -/
theorem birkhoff_theorem {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ doublyStochastic ℝ V) :
    ∃ (s : Finset (Equiv.Perm V)) (c : Equiv.Perm V → ℝ),
      (∀ σ ∈ s, 0 < c σ) ∧ ∑ σ ∈ s, c σ = 1 ∧ ∑ σ ∈ s, c σ • σ.permMatrix ℝ = M :=
  Matrix.exists_eq_sum_perm_pos_of_mem_doublyStochastic hM

/-- Support extraction from Birkhoff's theorem: if a doubly stochastic matrix `M` over a finite
type `V` is supported on a binary relation `N : V → V → Prop`, then there exists a permutation
`σ : Equiv.Perm V` with `∀ u, N u (σ u)`. -/
theorem exists_perm_of_doublyStochastic_support {V : Type*} [Fintype V] [DecidableEq V]
    {N : V → V → Prop} {M : Matrix V V ℝ} (hM : M ∈ doublyStochastic ℝ V)
    (hN : ∀ u v, M u v ≠ 0 → N u v) :
    ∃ σ : Equiv.Perm V, ∀ u, N u (σ u) :=
  Matrix.exists_perm_subset_of_mem_doublyStochastic hM hN

/-- If a relation `R : P → Q → Prop` between finite types admits a balanced weighting, then some
permutation of `P × Q` lies in `Relation.crossedSquare R`. -/
theorem exists_perm_crossedSquare_of_balancedWeighting {P Q : Type*} [Fintype P] [Fintype Q]
    {R : P → Q → Prop} (hR : Relation.HasBalancedWeighting R) :
    ∃ σ : Equiv.Perm (P × Q), ∀ u, Relation.crossedSquare R u (σ u) := by
  obtain ⟨_, _, _, hw⟩ := (Relation.hasBalancedWeighting_iff).mp hR
  exact Relation.exists_perm_crossedSquare_of_isBalancedWeighting hw

/-- The fiber weight `Relation.fiberWeight σ` of any permutation `σ : Equiv.Perm (P × Q)`
contained in `Relation.crossedSquare R` (with `P, Q` finite nonempty) is a balanced weighting of
`R` with marginal constants `(|Q|, |P|)`. -/
theorem isBalancedWeighting_fiberWeight_of_perm_crossedSquare {P Q : Type*} [Fintype P]
    [Fintype Q] [Nonempty P] [Nonempty Q] {R : P → Q → Prop} (σ : Equiv.Perm (P × Q))
    (hσ : ∀ u, Relation.crossedSquare R u (σ u)) :
    Relation.IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ)
      (Relation.fiberWeight σ) :=
  Relation.isBalancedWeighting_fiberWeight σ.bijective hσ

/-- If `P` and `Q` are finite nonempty and some permutation `σ : Equiv.Perm (P × Q)` lies in
`Relation.crossedSquare R`, then `Relation.fiberWeight σ` is a balanced weighting of `R` with
constants `|Q|` and `|P|` (and in particular `R` admits a balanced weighting). -/
theorem balancedWeighting_of_perm_crossedSquare {P Q : Type*} [Fintype P] [Fintype Q]
    [Nonempty P] [Nonempty Q] {R : P → Q → Prop}
    (h : ∃ σ : Equiv.Perm (P × Q), ∀ u, Relation.crossedSquare R u (σ u)) :
    ∃ σ : Equiv.Perm (P × Q),
      Relation.IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ)
        (Relation.fiberWeight σ) :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, isBalancedWeighting_fiberWeight_of_perm_crossedSquare σ hσ⟩

/-- Equivalence between existence of a balanced weighting of `R` and existence of a permutation of
`P × Q` contained in `Relation.crossedSquare R` for finite nonempty `P` and `Q`. -/
theorem hasBalancedWeighting_iff_exists_perm_crossedSquare {P Q : Type*} [Fintype P] [Fintype Q]
    [Nonempty P] [Nonempty Q] (R : P → Q → Prop) :
    Relation.HasBalancedWeighting R ↔
      ∃ σ : Equiv.Perm (P × Q), ∀ u, Relation.crossedSquare R u (σ u) :=
  Relation.hasBalancedWeighting_iff_exists_perm_crossedSquare R

/-- Row-sum asymmetry of fiber weights: for any function `f : P × Q → P × Q` whose graph lies in
`Relation.crossedSquare R`, `Relation.fiberWeight f` is nonnegative, vanishes off `R`, and has
every row sum equal to `|Q|` without requiring `f` to be bijective. -/
theorem fiberWeight_row_balanced_of_crossedSquare {P Q : Type*} [Fintype Q]
    {R : P → Q → Prop} {f : P × Q → P × Q} (hf : ∀ u, Relation.crossedSquare R u (f u)) :
    (∀ A D, 0 ≤ Relation.fiberWeight f A D) ∧
      (∀ A D, ¬ R A D → Relation.fiberWeight f A D = 0) ∧
      (∀ A, ∑ D : Q, Relation.fiberWeight f A D = (Fintype.card Q : ℝ)) :=
  ⟨Relation.fiberWeight_nonneg f, fun _ _ h ↦ Relation.fiberWeight_eq_zero_of_not_rel hf h,
    Relation.sum_fiberWeight_row f⟩

end BirkhoffAndCrossedSquare

/-! ### 3. Combinatorial $\mathcal{D}$-Classes and Principal Factor Assembly -/

section CombinatorialDClassesAndAssembly

/-- In a combinatorial $\mathcal{D}$-class `greenDClass a`, a pair `(i, j)` of an
$\mathcal{R}$-class and an $\mathcal{L}$-class lies in `dClassIdemRel a` if and only if its
canonical egg-box representative under `(dClassEquivProd hComb).symm` is idempotent. -/
theorem dClassIdemRel_iff_isIdempotentElem_of_combinatorial {S : Type*} [Semigroup S] {a : S}
    (hComb : IsCombinatorialOn (greenDClass a))
    (i : Quotient (greenRDSetoid a)) (j : Quotient (greenLDSetoid a)) :
    dClassIdemRel a i j ↔ IsIdempotentElem ((dClassEquivProd hComb).symm (i, j)).1 :=
  dClassIdemRel_iff_isIdempotentElem_symm_dClassEquivProd hComb i j

/-- In a combinatorial $\mathcal{D}$-class `greenDClass a`, two elements `x, y : greenDClass a`
are semigroup inverses if and only if their egg-box coordinate pairs under `dClassEquivProd hComb`
are related in `Relation.crossedSquare (dClassIdemRel a)`. -/
theorem isSemigroupInverse_iff_crossedSquare_of_combinatorial {S : Type*} [Semigroup S] {a : S}
    (hComb : IsCombinatorialOn (greenDClass a)) (x y : greenDClass a) :
    IsSemigroupInverse x.1 y.1 ↔
      Relation.crossedSquare (dClassIdemRel a)
        (dClassEquivProd hComb x) (dClassEquivProd hComb y) :=
  isSemigroupInverse_iff_crossedSquare_dClassEquivProd hComb x y

/-- Any $\mathcal{D}$-class admitting a permutation matching is regular. -/
theorem isRegularDClass_of_hasPermutationMatchingOn {S : Type*} [Semigroup S] {a : S}
    (hMatch : HasPermutationMatchingOn (greenDClass a)) : IsRegularDClass a := by
  rw [hasPermutationMatchingOn_iff] at hMatch
  obtain ⟨σ, hσ⟩ := hMatch
  rw [isRegularDClass_iff]
  intro x hx
  exact isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr
    ⟨(σ ⟨x, hx⟩).1, hσ ⟨x, hx⟩⟩

/-- If the structure matrix `dClassIdemRel a` of a finite $\mathcal{D}$-class admits a balanced
weighting, then `greenDClass a` is regular. -/
theorem isRegularDClass_of_hasBalancedWeighting {S : Type*} [Semigroup S] {a : S}
    [Fintype (Quotient (greenRDSetoid a))] [Fintype (Quotient (greenLDSetoid a))]
    (hBW : Relation.HasBalancedWeighting (dClassIdemRel a)) : IsRegularDClass a := by
  obtain ⟨b, posRight, w, hw⟩ := (Relation.hasBalancedWeighting_iff).mp hBW
  have ha : 0 < b := hw.pos_left
  have hRowSum : ∑ j : Quotient (greenLDSetoid a), w (Quotient.mk _ ⟨a, GreenD.refl a⟩) j = b :=
    hw.sum_row _
  have hNonempty : ∃ j, w (Quotient.mk _ ⟨a, GreenD.refl a⟩) j ≠ 0 := by
    by_contra hAllZero
    push Not at hAllZero
    rw [Finset.sum_eq_zero fun j _ ↦ hAllZero j] at hRowSum
    exact ha.ne hRowSum
  obtain ⟨j, hj⟩ := hNonempty
  have hRel : dClassIdemRel a (Quotient.mk _ ⟨a, GreenD.refl a⟩) j := by
    by_contra hNotRel
    exact hj (hw.eq_zero_of_not_rel hNotRel)
  refine Quotient.inductionOn j (fun y hRel' ↦ ?_) hRel
  obtain ⟨e, he_idem, hRea, _⟩ := (dClassIdemRel_mk a ⟨a, GreenD.refl a⟩ y).mp hRel'
  exact isRegularDClass_iff_exists_isIdempotentElem.mpr ⟨e, hRea.greenD, he_idem⟩

/-- Balanced-weighting characterization of permutation matchings on a combinatorial
$\mathcal{D}$-class whose $\mathcal{R}$- and $\mathcal{L}$-class quotients are finite:
`greenDClass a` admits a permutation matching if and only if its structure matrix
`dClassIdemRel a` admits a balanced weighting. (Regularity of `greenDClass a` is not needed for
the equivalence and holds automatically whenever either side holds.) -/
theorem theoremA {S : Type*} [Semigroup S] (a : S)
    [Fintype (Quotient (greenRDSetoid a))] [Fintype (Quotient (greenLDSetoid a))]
    (hComb : IsCombinatorialOn (greenDClass a)) :
    HasPermutationMatchingOn (greenDClass a) ↔ Relation.HasBalancedWeighting (dClassIdemRel a) := by
  have _ : Nonempty (Quotient (greenRDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  have _ : Nonempty (Quotient (greenLDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  refine ⟨fun hMatch ↦ ?_, fun hBW ↦ ?_⟩
  · rw [hasPermutationMatchingOn_iff] at hMatch
    obtain ⟨σ, hσ⟩ := hMatch
    obtain ⟨τ, hτ⟩ := balancedWeighting_of_perm_crossedSquare
      ⟨(dClassEquivProd hComb).permCongr σ, fun u ↦ by
        have hu := hσ ((dClassEquivProd hComb).symm u)
        rw [isSemigroupInverse_iff_crossedSquare_of_combinatorial hComb] at hu
        simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using hu⟩
    exact (Relation.hasBalancedWeighting_iff).mpr ⟨_, _, Relation.fiberWeight τ, hτ⟩
  · obtain ⟨τ, hτ⟩ := exists_perm_crossedSquare_of_balancedWeighting hBW
    rw [hasPermutationMatchingOn_iff]
    refine ⟨(dClassEquivProd hComb).symm.permCongr τ, fun x ↦ ?_⟩
    rw [isSemigroupInverse_iff_crossedSquare_of_combinatorial hComb, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hτ (dClassEquivProd hComb x)

/-- `Fintype`-bundle-free variant of the balanced-weighting characterization for a finite
combinatorial $\mathcal{D}$-class, synthesizing finiteness of the $\mathcal{R}$- and
$\mathcal{L}$-class quotients via `Fintype.ofFinite`. -/
theorem theoremA_of_finite {S : Type*} [Semigroup S] [Finite S] (a : S)
    (hComb : IsCombinatorialOn (greenDClass a)) :
    HasPermutationMatchingOn (greenDClass a) ↔
      @Relation.HasBalancedWeighting _ _
        (Fintype.ofFinite (Quotient (greenRDSetoid a)))
        (Fintype.ofFinite (Quotient (greenLDSetoid a)))
        (dClassIdemRel a) := by
  let _ := Fintype.ofFinite (Quotient (greenRDSetoid a))
  let _ := Fintype.ofFinite (Quotient (greenLDSetoid a))
  exact theoremA a hComb

/-- Combined regular-factor statement for a finite combinatorial regular $\mathcal{D}$-class:
the principal factor $\mathcal{H}$-quotient `PrincipalFactorHQuot isStable_of_finite a` is a
$0$-rectangular band, and `greenDClass a` admits a permutation matching if and only if
`dClassIdemRel a` admits a balanced weighting. -/
theorem theoremA_regular_factor {S : Type*} [Semigroup S] [Finite S] (a : S)
    [Fintype (Quotient (greenRDSetoid a))] [Fintype (Quotient (greenLDSetoid a))]
    (hReg : IsRegularDClass a) (hComb : IsCombinatorialOn (greenDClass a)) :
    IsZeroRectangularBand (PrincipalFactorHQuot isStable_of_finite a) ∧
      (HasPermutationMatchingOn (greenDClass a) ↔
        Relation.HasBalancedWeighting (dClassIdemRel a)) :=
  ⟨hReg.isZeroRectangularBand_principalFactorHQuot isStable_of_finite, theoremA a hComb⟩

/-- A principal factor $\mathcal{H}$-quotient `PrincipalFactorHQuot hSt a` admits a permutation
matching if and only if `dClassIdemRel a` admits a balanced weighting. -/
theorem hasPermutationMatching_principalFactorHQuot_iff_balancedWeighting
    {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S)
    [Fintype (Quotient (greenRDSetoid a))] [Fintype (Quotient (greenLDSetoid a))] :
    HasPermutationMatching (PrincipalFactorHQuot hSt a) ↔
      Relation.HasBalancedWeighting (dClassIdemRel a) :=
  hasPermutationMatching_principalFactorHQuot_iff_hasBalancedWeighting hSt a

/-- Global assembly for finite regular semigroups: `S` admits a permutation matching if and only if
every principal factor $\mathcal{H}$-quotient `PrincipalFactorHQuot isStable_of_finite x` is a
$0$-rectangular band whose structure matrix `dClassIdemRel x` admits a balanced weighting. -/
theorem cor_assemble {S : Type*} [Semigroup S] [Finite S]
    [∀ x : S, Fintype (Quotient (greenRDSetoid x))]
    [∀ x : S, Fintype (Quotient (greenLDSetoid x))]
    (hReg : IsRegular S) :
    HasPermutationMatching S ↔
      ∀ x : S, IsZeroRectangularBand (PrincipalFactorHQuot isStable_of_finite x) ∧
        Relation.HasBalancedWeighting (dClassIdemRel x) := by
  have hZRB : ∀ x : S, IsZeroRectangularBand (PrincipalFactorHQuot isStable_of_finite x) :=
    fun x ↦ IsRegular.isZeroRectangularBand_principalFactorHQuot isStable_of_finite hReg x
  exact hasPermutationMatching_iff_forall_hasBalancedWeighting_principalFactorHQuot.trans
    ⟨fun h x ↦ ⟨hZRB x, h x⟩, fun h x ↦ (h x).2⟩

/-- `Fintype`-bundle-free global assembly for finite regular semigroups using `Fintype.ofFinite`
on each $\mathcal{D}$-class quotient. -/
theorem cor_assemble_of_finite {S : Type*} [Semigroup S] [Finite S] (hReg : IsRegular S) :
    HasPermutationMatching S ↔
      ∀ x : S, IsZeroRectangularBand (PrincipalFactorHQuot isStable_of_finite x) ∧
        @Relation.HasBalancedWeighting _ _
          (Fintype.ofFinite (Quotient (greenRDSetoid x)))
          (Fintype.ofFinite (Quotient (greenLDSetoid x)))
          (dClassIdemRel x) := by
  have hZRB : ∀ x : S, IsZeroRectangularBand (PrincipalFactorHQuot isStable_of_finite x) :=
    fun x ↦ IsRegular.isZeroRectangularBand_principalFactorHQuot isStable_of_finite hReg x
  exact hasPermutationMatching_iff_forall_hasBalancedWeighting_of_finite.trans
    ⟨fun h x ↦ ⟨hZRB x, h x⟩, fun h x ↦ (h x).2⟩

/-- Principal-factor formulation of global assembly: a finite regular semigroup `S` admits a
permutation matching if and only if every principal factor $\mathcal{H}$-quotient
`PrincipalFactorHQuot isStable_of_finite x` is a $0$-rectangular band admitting a permutation
matching. -/
theorem cor_assemble_principalFactor {S : Type*} [Semigroup S] [Finite S] (hReg : IsRegular S) :
    HasPermutationMatching S ↔
      ∀ x : S, IsZeroRectangularBand (PrincipalFactorHQuot isStable_of_finite x) ∧
        HasPermutationMatching (PrincipalFactorHQuot isStable_of_finite x) := by
  have hZRB : ∀ x : S, IsZeroRectangularBand (PrincipalFactorHQuot isStable_of_finite x) :=
    fun x ↦ IsRegular.isZeroRectangularBand_principalFactorHQuot isStable_of_finite hReg x
  exact hasPermutationMatching_iff_forall_hasPermutationMatching_principalFactorHQuot.trans
    ⟨fun h x ↦ ⟨hZRB x, h x⟩, fun h x ↦ (h x).2⟩

end CombinatorialDClassesAndAssembly

/-! ### 4. Flow Network and Numerical Hall Criterion -/

section FlowAndHallCriterion

/-- Normalization of a balanced weighting: on finite nonempty types `P` and `Q`, scaling a
balanced weighting `w` with constants `(a, b)` by `|Q| / a` yields a balanced weighting with
canonical constants `(|Q|, |P|)`. -/
theorem balancedWeighting_normalize {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty P]
    [Nonempty Q] {R : P → Q → Prop} {a b : ℝ} {w : P → Q → ℝ}
    (hw : Relation.IsBalancedWeighting R a b w) :
    Relation.IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ)
      (fun i j ↦ (Fintype.card Q : ℝ) / a * w i j) :=
  hw.smul_div

/-- Equivalence between full-value flows of value `|P| * |Q|` on the four-layer network
`TauCeti.weightingCap R` and balanced weightings of `R` with normalized marginal constants
`(|Q|, |P|)`. -/
theorem exists_flow_weightingCap_iff_exists_normalized_balancedWeighting
    {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] (R : P → Q → Prop) :
    (∃ f : TauCeti.NonnegFlow (TauCeti.weightingCap R) .source .sink,
        f.val = (Fintype.card P : ℝ) * (Fintype.card Q : ℝ)) ↔
      ∃ w : P → Q → ℝ,
        Relation.IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ) w :=
  ⟨fun ⟨f, hf⟩ ↦ TauCeti.weightingCap_isBalancedWeighting_of_flow f hf,
   fun ⟨_, hw⟩ ↦ TauCeti.weightingFlow_of_isBalancedWeighting hw⟩

/-- Equivalence between full-value flows of value `|P| * |Q|` on `TauCeti.weightingCap R` and
existence of a balanced weighting of `R`. -/
theorem exists_flow_weightingCap_iff_hasBalancedWeighting
    {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] (R : P → Q → Prop) :
    (∃ f : TauCeti.NonnegFlow (TauCeti.weightingCap R) .source .sink,
        f.val = (Fintype.card P : ℝ) * (Fintype.card Q : ℝ)) ↔
      Relation.HasBalancedWeighting R :=
  (exists_flow_weightingCap_iff_exists_normalized_balancedWeighting R).trans
    ⟨fun ⟨w, hw⟩ ↦ (Relation.hasBalancedWeighting_iff).mpr ⟨_, _, w, hw⟩,
     Relation.HasBalancedWeighting.exists_isBalancedWeighting_card⟩

/-- Numerical Hall-type criterion for balanced weightings: on finite nonempty types `P` and `Q`,
a relation `R : P → Q → Prop` admits a balanced weighting if and only if
`|Q| * |X| ≤ |P| * |Relation.leftImage R X|` for every subset `X : Finset P`. -/
theorem thm_criterion {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q]
    (R : P → Q → Prop) :
    Relation.HasBalancedWeighting R ↔
      ∀ X : Finset P, Fintype.card Q * X.card ≤ Fintype.card P * (Relation.leftImage R X).card :=
  Relation.hasBalancedWeighting_iff_forall_card_le R

end FlowAndHallCriterion

/-! ### 5. Minimal Seven-Element Counterexample -/

section Counterexample

/-- The negative witness relation `Relation.exFailRel` on `Fin 3 × Fin 2` has no empty row and no
empty column, and `ZeroRectangularBand Relation.exFailRel` is a $0$-rectangular band. -/
theorem exFail_rows_and_cols_nonempty :
    (∀ i : Fin 3, ∃ j : Fin 2, Relation.exFailRel i j) ∧
      (∀ j : Fin 2, ∃ i : Fin 3, Relation.exFailRel i j) ∧
      IsZeroRectangularBand (ZeroRectangularBand Relation.exFailRel) :=
  ⟨Relation.exFailRel_rows_nonempty, Relation.exFailRel_cols_nonempty,
    isZeroRectangularBand_zeroRectangularBand_exFailRel.2.2⟩

/-- Both `(0, 0)` and `(1, 0)` in `Fin 3 × Fin 2` are related in
`Relation.crossedSquare Relation.exFailRel` exclusively to `(2, 1)`. -/
theorem exFail_crossedSquare_isolated :
    (∀ v : Fin 3 × Fin 2,
        Relation.crossedSquare Relation.exFailRel (0, 0) v ↔ v = (2, 1)) ∧
      (∀ v : Fin 3 × Fin 2,
        Relation.crossedSquare Relation.exFailRel (1, 0) v ↔ v = (2, 1)) := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;>
  · rw [Relation.crossedSquare_iff, Relation.exFailRel_iff, Relation.exFailRel_iff]
    rcases v with ⟨c, d⟩
    fin_cases c <;> fin_cases d <;> simp

/-- Every element of `Fin 3 × Fin 2` has at least one neighbor in
`Relation.crossedSquare Relation.exFailRel`. -/
theorem exFail_crossedSquare_nonempty :
    ∀ u : Fin 3 × Fin 2, ∃ v : Fin 3 × Fin 2, Relation.crossedSquare Relation.exFailRel u v :=
  Relation.exFailRel_crossedSquare_nonempty

/-- Explicit numerical Hall violation on `Relation.exFailRel`: taking `X = {0, 1}` gives
`Relation.leftImage Relation.exFailRel X = {1}`, so `|Q| * |X| = 4 > 3 = |P| * |R(X)|`. -/
theorem exFail_hall_violation :
    let X : Finset (Fin 3) := {0, 1}
    Relation.leftImage Relation.exFailRel X = {1} ∧
      Fintype.card (Fin 2) * X.card = 4 ∧
      Fintype.card (Fin 3) * (Relation.leftImage Relation.exFailRel X).card = 3 ∧
      Fintype.card (Fin 3) * (Relation.leftImage Relation.exFailRel X).card <
        Fintype.card (Fin 2) * X.card := by
  intro X
  have himg : Relation.leftImage Relation.exFailRel X = {1} := by
    ext j; fin_cases j <;> simp [X]
  refine ⟨himg, ?_, ?_, ?_⟩
  · simp [X]
  · rw [himg]; simp
  · rw [himg]; simp [X]

/-- Consequently `Relation.exFailRel` admits no balanced weighting,
`Relation.crossedSquare Relation.exFailRel` contains no permutation, and neither
`ZeroRectangularBand Relation.exFailRel` nor its unique nonzero $\mathcal{D}$-class admits a
permutation matching. -/
theorem exFail_no_balancedWeighting_no_matching :
    ¬ Relation.HasBalancedWeighting Relation.exFailRel ∧
      (¬ ∃ σ : Equiv.Perm (Fin 3 × Fin 2),
        ∀ u, Relation.crossedSquare Relation.exFailRel u (σ u)) ∧
      ¬ HasPermutationMatching (ZeroRectangularBand Relation.exFailRel) ∧
      ∀ {x : ZeroRectangularBand Relation.exFailRel}, x ≠ 0 →
        ¬ HasPermutationMatchingOn (greenDClass x) := by
  refine ⟨Relation.not_hasBalancedWeighting_exFailRel, fun ⟨σ, hσ⟩ ↦ ?_,
    not_hasPermutationMatching_zeroRectangularBand_exFailRel,
    fun hx ↦ not_hasPermutationMatchingOn_zeroRectangularBand_exFailRel hx⟩
  have h0 : σ (0, 0) = (2, 1) := (exFail_crossedSquare_isolated.1 (σ (0, 0))).mp (hσ (0, 0))
  have h1 : σ (1, 0) = (2, 1) := (exFail_crossedSquare_isolated.2 (σ (1, 0))).mp (hσ (1, 0))
  exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

end Counterexample

end Semigroup.BalancedMatching
