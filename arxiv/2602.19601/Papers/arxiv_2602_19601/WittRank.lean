module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Chapovskyi and A. Petravchuk, "A family of maximal subalgebras of the Lie algebra $W_n(K)$",
arXiv:2602.19601 (arXiv:2602.19601v1), https://arxiv.org/abs/2602.19601v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2602_19601.WittAlgebra

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial Subalgebras, Polynomial Ideals, and Rank over $P_n$

This module formalizes the $P_n$-module structure, rational-function rank, flatness/exactness
properties, Noetherianity, and ideal-multiple tools for the Witt Lie algebra
$W_n(K) = \mathrm{Der}_K(K[x_1, \dots, x_n])$ used in Sections 1 and 3 of `arXiv:2602.19601v1`.

## Main declarations

- `Papers.arxiv_2602_19601.RatFunc`: the rational function field
  $R_n = \mathrm{Frac}(P_n) = K(x_1, \dots, x_n)$.
- `Papers.arxiv_2602_19601.IsPolynomialSubalgebra`,
  `Papers.arxiv_2602_19601.polySubmodule`: polynomial subalgebras of $W_n(K)$ and their
  induced $P_n$-submodules.
- `Papers.arxiv_2602_19601.IsPolynomialIdeal`,
  `Papers.arxiv_2602_19601.idealPolySubmodule`: polynomial ideals of a Lie subalgebra
  $L \le W_n(K)$ and closure under arbitrary suprema (`isPolynomialIdeal_sSup`).
- `Papers.arxiv_2602_19601.moduleRank`, `Papers.arxiv_2602_19601.subsetRank`: the rank
  $\mathrm{rk}\, M = \dim_{R_n}(R_n \otimes_{P_n} M)$ of a $P_n$-module and of a subset.
- `Papers.arxiv_2602_19601.moduleRank_witt`,
  `Papers.arxiv_2602_19601.moduleRank_add_quotient`,
  `Papers.arxiv_2602_19601.subsetRank_quotient_eq`,
  `Papers.arxiv_2602_19601.subsetRank_le_of_vanish_init`: rank of $W_n(K)$, exactness of
  tensoring with $R_n$, quotient rank formulas, and rank bounds for vanishing initial coordinates.
- `Papers.arxiv_2602_19601.witt_isNoetherian`,
  `Papers.arxiv_2602_19601.fg_of_isPolynomialSubalgebra`,
  `Papers.arxiv_2602_19601.idealMulSubmodule`,
  `Papers.arxiv_2602_19601.moduleRank_ideal_smul`,
  `Papers.arxiv_2602_19601.exists_nonzero_smul_witt_le_of_moduleRank_eq`: Noetherianity of
  $W_n(K)$ over $P_n$, preservation of rank under multiplication by nonzero ideals
  $I \trianglelefteq P_n$, and existence of a nonzero $h \in P_n$ with $h W_n(K) \subseteq N$
  when $\mathrm{rk}\, N = n$.

## Source correspondence

- Section 1 (`arXiv:2602.19601v1`): `RatFunc`, `moduleRank`, `subsetRank`,
  `IsPolynomialSubalgebra`, `IsPolynomialIdeal`.
- Section 3 (`arXiv:2602.19601v1`): `witt_isNoetherian`, `fg_of_isPolynomialSubalgebra`,
  `idealMulSubmodule`, `moduleRank_ideal_smul`, `isPolynomialIdeal_sSup`,
  `subsetRank_quotient_eq`, `exists_nonzero_smul_witt_le_of_moduleRank_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_19601

open MvPolynomial
open scoped TensorProduct

/-- The rational function field $R_n = K(x_1, \dots, x_n) = \mathrm{Frac}(P_n)$. -/
abbrev RatFunc (K : Type*) (n : ℕ) [CommRing K] : Type _ :=
  FractionRing (Poly K n)

section PolynomialSubstructures

variable {K : Type*} [CommRing K] {n : ℕ}

/-- A Lie subalgebra $L \le W_n(K)$ is a polynomial subalgebra if $P_n L = L$, i.e., $L$ is
closed under scalar multiplication by `Poly K n`. -/
def IsPolynomialSubalgebra (L : LieSubalgebra K (Witt K n)) : Prop :=
  ∀ (f : Poly K n) {D : Witt K n}, D ∈ L → f • D ∈ L

/-- Characterization of `IsPolynomialSubalgebra`. -/
theorem isPolynomialSubalgebra_iff (L : LieSubalgebra K (Witt K n)) :
    IsPolynomialSubalgebra L ↔ ∀ (f : Poly K n) {D : Witt K n}, D ∈ L → f • D ∈ L :=
  Iff.rfl

/-- View a polynomial Lie subalgebra $L \le W_n(K)$ as a `Poly K n`-submodule of `Witt K n`. -/
noncomputable def polySubmodule (L : LieSubalgebra K (Witt K n)) (hL : IsPolynomialSubalgebra L) :
    Submodule (Poly K n) (Witt K n) where
  carrier := L
  add_mem' := L.add_mem
  zero_mem' := L.zero_mem
  smul_mem' f _ hD := hL f hD

/-- Membership in `polySubmodule L hL` coincides with membership in `L`. -/
@[simp]
theorem mem_polySubmodule (L : LieSubalgebra K (Witt K n)) (hL : IsPolynomialSubalgebra L)
    {D : Witt K n} :
    D ∈ polySubmodule L hL ↔ D ∈ L :=
  Iff.rfl

/-- Underlying set of `polySubmodule L hL`. -/
theorem coe_polySubmodule (L : LieSubalgebra K (Witt K n)) (hL : IsPolynomialSubalgebra L) :
    (polySubmodule L hL : Set (Witt K n)) = L := by
  ext D
  exact mem_polySubmodule L hL

/-- A Lie ideal $J \trianglelefteq L$ of a subalgebra $L \le W_n(K)$ is a polynomial ideal if
its image in $W_n(K)$ is closed under scalar multiplication by `Poly K n`. -/
def IsPolynomialIdeal {L : LieSubalgebra K (Witt K n)} (J : LieIdeal K L) : Prop :=
  ∀ (f : Poly K n) (D : L), D ∈ J → ∃ E ∈ J, (E : Witt K n) = f • (D : Witt K n)

/-- Characterization of `IsPolynomialIdeal`. -/
theorem isPolynomialIdeal_iff {L : LieSubalgebra K (Witt K n)} (J : LieIdeal K L) :
    IsPolynomialIdeal J ↔
      ∀ (f : Poly K n) (D : L), D ∈ J → ∃ E ∈ J, (E : Witt K n) = f • (D : Witt K n) :=
  Iff.rfl

/-- View a polynomial Lie ideal $J \trianglelefteq L$ as a `Poly K n`-submodule of `Witt K n`. -/
noncomputable def idealPolySubmodule {L : LieSubalgebra K (Witt K n)} (J : LieIdeal K L)
    (hJ : IsPolynomialIdeal J) : Submodule (Poly K n) (Witt K n) where
  carrier := {D : Witt K n | ∃ E ∈ J, (E : Witt K n) = D}
  add_mem' := by
    rintro _ _ ⟨E₁, h₁, rfl⟩ ⟨E₂, h₂, rfl⟩
    exact ⟨E₁ + E₂, J.add_mem h₁ h₂, rfl⟩
  zero_mem' := ⟨0, J.zero_mem, rfl⟩
  smul_mem' f _ := by
    rintro ⟨E, hE, rfl⟩
    exact hJ f E hE

/-- Membership in `idealPolySubmodule J hJ`. -/
@[simp]
theorem mem_idealPolySubmodule {L : LieSubalgebra K (Witt K n)} {J : LieIdeal K L}
    (hJ : IsPolynomialIdeal J) {D : Witt K n} :
    D ∈ idealPolySubmodule J hJ ↔ ∃ E ∈ J, (E : Witt K n) = D :=
  Iff.rfl

/-- Coerced membership in `idealPolySubmodule J hJ` coincides with membership in `J`. -/
theorem coe_mem_idealPolySubmodule_iff {L : LieSubalgebra K (Witt K n)} {J : LieIdeal K L}
    (hJ : IsPolynomialIdeal J) {D : L} :
    (D : Witt K n) ∈ idealPolySubmodule J hJ ↔ D ∈ J := by
  rw [mem_idealPolySubmodule]
  exact ⟨fun ⟨E, hE, hEq⟩ => Subtype.coe_injective hEq ▸ hE, fun hD => ⟨D, hD, rfl⟩⟩

/-- The `Poly K n`-submodule associated with a polynomial ideal `J` equals the `Poly K n`-span
of its image in `Witt K n`. -/
theorem idealPolySubmodule_eq_span {L : LieSubalgebra K (Witt K n)} {J : LieIdeal K L}
    (hJ : IsPolynomialIdeal J) :
    idealPolySubmodule J hJ = Submodule.span (Poly K n) (Subtype.val '' (J : Set L)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨E, hE, rfl⟩
    exact Submodule.subset_span ⟨E, hE, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact ⟨E, hE, rfl⟩

/-- The zero ideal `⊥` of any Lie subalgebra `L ≤ Witt K n` is a polynomial ideal. -/
theorem isPolynomialIdeal_bot (L : LieSubalgebra K (Witt K n)) :
    IsPolynomialIdeal (⊥ : LieIdeal K L) := by
  intro f D hD
  rw [LieSubmodule.mem_bot] at hD
  subst hD
  exact ⟨0, LieSubmodule.zero_mem _, by simp⟩

/-- The supremum of an arbitrary family of polynomial ideals of `L` is a polynomial ideal. -/
theorem isPolynomialIdeal_sSup {L : LieSubalgebra K (Witt K n)} {S : Set (LieIdeal K L)}
    (hS : ∀ J ∈ S, IsPolynomialIdeal J) :
    IsPolynomialIdeal (sSup S) := by
  classical
  intro f D hD
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sSup_toSubmodule] at hD
  obtain ⟨s, hs, hDs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hD
  clear hD
  induction s using Finset.induction_on generalizing D with
  | empty =>
    have hD0 : D = 0 := by simpa using hDs
    subst hD0
    exact ⟨0, LieSubmodule.zero_mem _, by simp⟩
  | insert p t hpt ih =>
    rw [Finset.iSup_insert] at hDs
    obtain ⟨D₁, hD₁, D₂, hD₂, rfl⟩ := Submodule.mem_sup.mp hDs
    obtain ⟨J, hJS, rfl⟩ := hs (Finset.mem_insert_self p t)
    obtain ⟨E₁, hE₁J, hE₁⟩ := hS J hJS f D₁ hD₁
    obtain ⟨E₂, hE₂S, hE₂⟩ := ih D₂ (fun q hq => hs (Finset.mem_insert_of_mem hq)) hD₂
    have hE₁S : E₁ ∈ sSup S := (le_sSup hJS) hE₁J
    refine ⟨E₁ + E₂, (sSup S).add_mem hE₁S hE₂S, ?_⟩
    change (E₁ : Witt K n) + (E₂ : Witt K n) = f • ((D₁ : Witt K n) + (D₂ : Witt K n))
    rw [hE₁, hE₂, smul_add]

/-- The binary supremum of two polynomial ideals of `L` is a polynomial ideal. -/
theorem isPolynomialIdeal_sup {L : LieSubalgebra K (Witt K n)} {J₁ J₂ : LieIdeal K L}
    (h₁ : IsPolynomialIdeal J₁) (h₂ : IsPolynomialIdeal J₂) :
    IsPolynomialIdeal (J₁ ⊔ J₂) := by
  rw [← sSup_pair]
  refine isPolynomialIdeal_sSup ?_
  rintro J (rfl | rfl) <;> assumption

end PolynomialSubstructures

section RankDefs

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The rank of a `Poly K n`-module `M`, defined as $\dim_{R_n}(R_n \otimes_{P_n} M)$. -/
noncomputable def moduleRank (n : ℕ) (M : Type*) [AddCommGroup M] [Module (Poly K n) M] : ℕ :=
  Module.finrank (RatFunc K n) (RatFunc K n ⊗[Poly K n] M)

/-- The rank of a subset `S` of a `Poly K n`-module `M`, defined as the rank of its
`Poly K n`-span. -/
noncomputable def subsetRank (n : ℕ) {M : Type*} [AddCommGroup M] [Module (Poly K n) M]
    (S : Set M) : ℕ :=
  moduleRank (K := K) n (Submodule.span (Poly K n) S)

/-- Definitional unfolding of `moduleRank`. -/
theorem moduleRank_def (M : Type*) [AddCommGroup M] [Module (Poly K n) M] :
    moduleRank (K := K) n M = Module.finrank (RatFunc K n) (RatFunc K n ⊗[Poly K n] M) := by
  rw [moduleRank]

/-- Definitional unfolding of `subsetRank`. -/
theorem subsetRank_def {M : Type*} [AddCommGroup M] [Module (Poly K n) M] (S : Set M) :
    subsetRank (K := K) n S = moduleRank (K := K) n (Submodule.span (Poly K n) S) := by
  rw [subsetRank]

/-- Linearly equivalent `Poly K n`-modules have the same `moduleRank`. -/
theorem moduleRank_congr {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (Poly K n) M₁]
    [AddCommGroup M₂] [Module (Poly K n) M₂] (e : M₁ ≃ₗ[Poly K n] M₂) :
    moduleRank (K := K) n M₁ = moduleRank (K := K) n M₂ :=
  (e.baseChange (Poly K n) (RatFunc K n) M₁ M₂).finrank_eq

/-- The rank of the top submodule `⊤` equals `moduleRank n M`. -/
@[simp]
theorem moduleRank_top (M : Type*) [AddCommGroup M] [Module (Poly K n) M] :
    moduleRank (K := K) n (⊤ : Submodule (Poly K n) M) = moduleRank (K := K) n M :=
  moduleRank_congr Submodule.topEquiv

/-- The rank of the span of `S` equals the rank of `S`. -/
@[simp]
theorem subsetRank_span_eq {M : Type*} [AddCommGroup M] [Module (Poly K n) M] (S : Set M) :
    subsetRank (K := K) n (Submodule.span (Poly K n) S : Set M) = subsetRank (K := K) n S := by
  rw [subsetRank_def, Submodule.span_span, subsetRank_def]

section Nontrivial

variable [Nontrivial K]

/-- The rank of the zero submodule `⊥` is `0`. -/
@[simp]
theorem moduleRank_bot (M : Type*) [AddCommGroup M] [Module (Poly K n) M] :
    moduleRank (K := K) n (⊥ : Submodule (Poly K n) M) = 0 := by
  rw [moduleRank_def]
  exact Module.finrank_zero_of_subsingleton

/-- The rank of the empty set is `0`. -/
@[simp]
theorem subsetRank_empty (M : Type*) [AddCommGroup M] [Module (Poly K n) M] :
    subsetRank (K := K) n (∅ : Set M) = 0 := by
  rw [subsetRank_def, Submodule.span_empty, moduleRank_bot]

/-- The rank of `(⊥ : Set M)` is `0`. -/
theorem subsetRank_bot (M : Type*) [AddCommGroup M] [Module (Poly K n) M] :
    subsetRank (K := K) n (⊥ : Set M) = 0 := by
  simp

/-- The rank of `{0}` is `0`. -/
@[simp]
theorem subsetRank_singleton_zero (M : Type*) [AddCommGroup M] [Module (Poly K n) M] :
    subsetRank (K := K) n ({0} : Set M) = 0 := by
  rw [subsetRank_def, Submodule.span_singleton_eq_bot.mpr rfl, moduleRank_bot]

end Nontrivial

end RankDefs

section FlatnessAndExactness

/-- `RatFunc K n ⊗[Poly K n] Witt K n` is finite-dimensional over `RatFunc K n`. -/
theorem finite_tensorProduct_witt (K : Type*) [CommRing K] (n : ℕ) :
    Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] Witt K n) :=
  Module.Finite.of_basis ((wittBasis K n).baseChange (RatFunc K n))

/-- The Witt Lie algebra $W_n(K)$ has rank $n$ over $P_n$. -/
@[simp]
theorem moduleRank_witt (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    moduleRank (K := K) n (Witt K n) = n := by
  rw [moduleRank_def]
  have := finite_tensorProduct_witt K n
  rw [Module.finrank_eq_card_basis ((wittBasis K n).baseChange (RatFunc K n)), Fintype.card_fin]

/-- The entire space $W_n(K)$ has subset rank $n$ over $P_n$. -/
@[simp]
theorem subsetRank_univ_witt (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    subsetRank (K := K) n (Set.univ : Set (Witt K n)) = n := by
  rw [subsetRank_def, Submodule.span_univ, moduleRank_top, moduleRank_witt]

/-- Tensoring a submodule inclusion with `RatFunc K n` is injective by flatness of
localization. -/
theorem lTensor_subtype_injective {K : Type*} [CommRing K] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module (Poly K n) M] (N : Submodule (Poly K n) M) :
    Function.Injective (N.subtype.baseChange (RatFunc K n)) := by
  have : Module.Flat (Poly K n) (RatFunc K n) :=
    IsLocalization.flat (RatFunc K n) (nonZeroDivisors (Poly K n))
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective

variable {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}

/-- If `RatFunc K n ⊗[Poly K n] M` is finite-dimensional over `RatFunc K n`, then so is
`RatFunc K n ⊗[Poly K n] N` for every `Poly K n`-submodule `N ≤ M`. -/
theorem finite_tensorProduct_ratFunc_of_submodule {M : Type*} [AddCommGroup M]
    [Module (Poly K n) M] [Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] M)]
    (N : Submodule (Poly K n) M) :
    Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] N) :=
  Module.Finite.of_injective (N.subtype.baseChange (RatFunc K n)) (lTensor_subtype_injective N)

/-- For any `Poly K n`-submodule `N ≤ Witt K n`, `RatFunc K n ⊗[Poly K n] N` is
finite-dimensional over `RatFunc K n`. -/
theorem finite_tensorProduct_ratFunc_witt_submodule (N : Submodule (Poly K n) (Witt K n)) :
    Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] N) := by
  have := finite_tensorProduct_witt K n
  exact finite_tensorProduct_ratFunc_of_submodule N

/-- A submodule has rank at most that of the ambient module when the ambient module has
finite-dimensional base change to `RatFunc K n`. -/
theorem moduleRank_submodule_le {M : Type*} [AddCommGroup M] [Module (Poly K n) M]
    [Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] M)]
    (N : Submodule (Poly K n) M) :
    moduleRank (K := K) n N ≤ moduleRank (K := K) n M :=
  LinearMap.finrank_le_finrank_of_injective (lTensor_subtype_injective N)

/-- Monotonicity of `moduleRank` for submodules of a module with finite-dimensional base
change to `RatFunc K n`. -/
theorem moduleRank_le_of_le_of_finite {M : Type*} [AddCommGroup M] [Module (Poly K n) M]
    [Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] M)]
    {N₁ N₂ : Submodule (Poly K n) M} (h : N₁ ≤ N₂) :
    moduleRank (K := K) n N₁ ≤ moduleRank (K := K) n N₂ := by
  have : Module.Flat (Poly K n) (RatFunc K n) :=
    IsLocalization.flat (RatFunc K n) (nonZeroDivisors (Poly K n))
  have := finite_tensorProduct_ratFunc_of_submodule N₂
  have hinj : Function.Injective ((Submodule.inclusion h).baseChange (RatFunc K n)) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.inclusion_injective h)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Monotonicity of `moduleRank` for `Poly K n`-submodules of `Witt K n`. -/
theorem moduleRank_le_of_le {N₁ N₂ : Submodule (Poly K n) (Witt K n)} (h : N₁ ≤ N₂) :
    moduleRank (K := K) n N₁ ≤ moduleRank (K := K) n N₂ := by
  have := finite_tensorProduct_witt K n
  exact moduleRank_le_of_le_of_finite h

/-- Every `Poly K n`-submodule of `Witt K n` has rank at most `n`. -/
theorem moduleRank_le_witt (N : Submodule (Poly K n) (Witt K n)) :
    moduleRank (K := K) n N ≤ n := by
  have := finite_tensorProduct_witt K n
  exact (moduleRank_submodule_le N).trans_eq (moduleRank_witt K n)

/-- Monotonicity of `subsetRank` in a module with finite-dimensional base change to
`RatFunc K n`. -/
theorem subsetRank_mono {M : Type*} [AddCommGroup M] [Module (Poly K n) M]
    [Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] M)]
    {S T : Set M} (h : S ⊆ T) :
    subsetRank (K := K) n S ≤ subsetRank (K := K) n T := by
  rw [subsetRank_def, subsetRank_def]
  exact moduleRank_le_of_le_of_finite (Submodule.span_mono h)

/-- Monotonicity of `subsetRank` for subsets of `Witt K n`. -/
theorem subsetRank_witt_mono {S T : Set (Witt K n)} (h : S ⊆ T) :
    subsetRank (K := K) n S ≤ subsetRank (K := K) n T := by
  have := finite_tensorProduct_witt K n
  exact subsetRank_mono h

/-- Every subset of `Witt K n` has rank at most `n`. -/
theorem subsetRank_le_witt (S : Set (Witt K n)) :
    subsetRank (K := K) n S ≤ n := by
  rw [subsetRank_def]
  exact moduleRank_le_witt (Submodule.span (Poly K n) S)

/-- Additivity of `moduleRank` in short exact sequences `0 → N → M → M ⧸ N → 0` when
`RatFunc K n ⊗[Poly K n] M` is finite-dimensional over `RatFunc K n`. -/
theorem moduleRank_add_quotient {M : Type*} [AddCommGroup M] [Module (Poly K n) M]
    [Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] M)]
    (N : Submodule (Poly K n) M) :
    moduleRank (K := K) n N + moduleRank (K := K) n (M ⧸ N) = moduleRank (K := K) n M := by
  let f : RatFunc K n ⊗[Poly K n] N →ₗ[RatFunc K n] RatFunc K n ⊗[Poly K n] M :=
    N.subtype.baseChange (RatFunc K n)
  let g : RatFunc K n ⊗[Poly K n] M →ₗ[RatFunc K n] RatFunc K n ⊗[Poly K n] (M ⧸ N) :=
    N.mkQ.baseChange (RatFunc K n)
  have hfg : LinearMap.ker g = LinearMap.range f := by
    ext x
    have hlt := SetLike.ext_iff.mp (_root_.lTensor_mkQ (RatFunc K n) N) x
    rw [LinearMap.mem_ker, LinearMap.mem_range] at hlt ⊢
    simpa [g, f, LinearMap.baseChange_eq_lTensor] using hlt
  have hgsurj : Function.Surjective g :=
    LinearMap.baseChange_surjective (RatFunc K n) (Submodule.mkQ_surjective N)
  have hgrange : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hgsurj
  have hrank := g.finrank_range_add_finrank_ker
  rw [hgrange, finrank_top, hfg, LinearMap.finrank_range_of_inj (lTensor_subtype_injective N)]
    at hrank
  rw [add_comm]
  exact hrank

/-- Additivity of `moduleRank` for a `Poly K n`-submodule of `Witt K n` and its quotient. -/
theorem moduleRank_add_witt_quotient (N : Submodule (Poly K n) (Witt K n)) :
    moduleRank (K := K) n N + moduleRank (K := K) n (Witt K n ⧸ N) = n := by
  have := finite_tensorProduct_witt K n
  rw [moduleRank_add_quotient N, moduleRank_witt]

/-- Quotient rank additivity for `J ⊆ Witt K n` containing a `Poly K n`-submodule `M₀`:
`moduleRank n M₀ + subsetRank n (q '' J) = subsetRank n J`. -/
theorem subsetRank_quotient_eq (M₀ : Submodule (Poly K n) (Witt K n)) (J : Set (Witt K n))
    (hM₀ : M₀ ≤ Submodule.span (Poly K n) J) :
    moduleRank (K := K) n M₀ + subsetRank (K := K) n (Submodule.Quotient.mk (p := M₀) '' J) =
      subsetRank (K := K) n J := by
  let S : Submodule (Poly K n) (Witt K n) := Submodule.span (Poly K n) J
  let f : S →ₗ[Poly K n] (Witt K n ⧸ M₀) := M₀.mkQ.domRestrict S
  have hrange : LinearMap.range f =
      Submodule.span (Poly K n) (Submodule.Quotient.mk (p := M₀) '' J) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span]
    rfl
  have hker_eq : LinearMap.ker f = M₀.comap S.subtype := by
    ext x
    simp [f]
  let e₁ : LinearMap.ker f ≃ₗ[Poly K n] M₀ :=
    (LinearEquiv.ofEq _ _ hker_eq).trans
      ((Submodule.equivSubtypeMap S (M₀.comap S.subtype)).trans
        (LinearEquiv.ofEq _ _ (by rw [Submodule.map_comap_subtype, inf_eq_right.mpr hM₀])))
  let e₂ : (S ⧸ LinearMap.ker f) ≃ₗ[Poly K n]
      Submodule.span (Poly K n) (Submodule.Quotient.mk (p := M₀) '' J) :=
    f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)
  have := finite_tensorProduct_ratFunc_witt_submodule S
  have hadd := moduleRank_add_quotient (K := K) (n := n) (LinearMap.ker f)
  rw [moduleRank_congr e₁, moduleRank_congr e₂, ← subsetRank_def, ← subsetRank_def] at hadd
  exact hadd

/-- If a quotient image of `J` modulo `M₀` has rank `< n - moduleRank n M₀`, then `J` has
rank `< n`. -/
theorem moduleRank_quotient_ideal_lt (M₀ : Submodule (Poly K n) (Witt K n)) (J : Set (Witt K n))
    (hM₀ : M₀ ≤ Submodule.span (Poly K n) J)
    (hlt : subsetRank (K := K) n (Submodule.Quotient.mk (p := M₀) '' J) <
      n - moduleRank (K := K) n M₀) :
    subsetRank (K := K) n J < n := by
  rw [← subsetRank_quotient_eq M₀ J hM₀]
  omega

/-- If every derivation in `S ⊆ Witt K n` vanishes on the first `s` coordinates, then
`subsetRank n S ≤ n - s`. -/
theorem subsetRank_le_of_vanish_init {n s : ℕ} {S : Set (Witt K n)}
    (hS : ∀ D ∈ S, ∀ i : Fin n, i.1 < s → D (X i) = 0) :
    subsetRank (K := K) n S ≤ n - s := by
  let N₀ : Submodule (Poly K n) (Witt K n) :=
    { carrier := {D | ∀ i : Fin n, i.1 < s → D (X i) = 0}
      add_mem' := fun {D₁ D₂} h₁ h₂ i hi => by simp [h₁ i hi, h₂ i hi]
      zero_mem' := fun i _ => by simp
      smul_mem' := fun p D hD i hi => by simp [smul_apply, smul_eq_mul, hD i hi] }
  have hle : Submodule.span (Poly K n) S ≤ N₀ := Submodule.span_le.mpr hS
  let φ : N₀ →ₗ[Poly K n] (Fin (n - s) → Poly K n) :=
    { toFun := fun D j => D.1 (X ⟨s + j.1, by omega⟩)
      map_add' := fun D₁ D₂ => by ext j; simp
      map_smul' := fun p D => by ext j; simp [smul_apply, smul_eq_mul] }
  have hφ_inj : Function.Injective φ := by
    intro D₁ D₂ h
    apply Subtype.ext
    apply MvPolynomial.derivation_ext
    intro i
    by_cases hi : i.1 < s
    · rw [D₁.2 i hi, D₂.2 i hi]
    · have hj : i.1 - s < n - s := by omega
      have hval := congrFun h ⟨i.1 - s, hj⟩
      have hidx : (⟨s + (i.1 - s), by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))
      simpa [φ, hidx] using hval
  have : Module.Flat (Poly K n) (RatFunc K n) :=
    IsLocalization.flat (RatFunc K n) (nonZeroDivisors (Poly K n))
  have hbc_inj : Function.Injective (φ.baseChange (RatFunc K n)) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap φ hφ_inj
  let e : RatFunc K n ⊗[Poly K n] (Fin (n - s) → Poly K n) ≃ₗ[RatFunc K n]
      (Fin (n - s) → RatFunc K n) :=
    TensorProduct.piScalarRight (Poly K n) (RatFunc K n) (RatFunc K n) (Fin (n - s))
  have hfin_fun : Module.Finite (RatFunc K n) (Fin (n - s) → RatFunc K n) := inferInstance
  have hfin_tp :
      Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] (Fin (n - s) → Poly K n)) :=
    Module.Finite.equiv e.symm
  have hle_N₀ : moduleRank (K := K) n N₀ ≤ n - s := by
    have h1 : moduleRank (K := K) n N₀ ≤ moduleRank (K := K) n (Fin (n - s) → Poly K n) :=
      LinearMap.finrank_le_finrank_of_injective hbc_inj
    have h2 : moduleRank (K := K) n (Fin (n - s) → Poly K n) = n - s := by
      rw [moduleRank_def, e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact h1.trans_eq h2
  rw [subsetRank_def]
  exact (moduleRank_le_of_le hle).trans hle_N₀

/-- Every nonzero `Poly K n`-submodule of `Witt K n` has strictly positive rank. -/
theorem moduleRank_pos_of_ne_bot {N : Submodule (Poly K n) (Witt K n)} (hN : N ≠ ⊥) :
    0 < moduleRank (K := K) n N := by
  obtain ⟨D, hDN, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  let φ : Poly K n →ₗ[Poly K n] N :=
    { toFun := fun f => ⟨f • D, N.smul_mem f hDN⟩
      map_add' := fun f g => Subtype.ext (add_smul f g D)
      map_smul' := fun f g => Subtype.ext (mul_smul f g D) }
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    have hsub : (f - g) • D = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact congrArg Subtype.val hfg
    obtain ⟨i, hi⟩ : ∃ i : Fin n, D (X i) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hD0 (MvPolynomial.derivation_ext hnone)
    have hmul : (f - g) * D (X i) = 0 := by
      have := congrArg (fun E : Witt K n => E (X i)) hsub
      simpa [smul_apply, smul_eq_mul] using this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hi)
  have : Module.Flat (Poly K n) (RatFunc K n) :=
    IsLocalization.flat (RatFunc K n) (nonZeroDivisors (Poly K n))
  have hbc_inj : Function.Injective (φ.baseChange (RatFunc K n)) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap φ hφ_inj
  have := finite_tensorProduct_ratFunc_witt_submodule N
  have h1 : moduleRank (K := K) n (Poly K n) ≤ moduleRank (K := K) n N :=
    LinearMap.finrank_le_finrank_of_injective hbc_inj
  have hself : moduleRank (K := K) n (Poly K n) = 1 := by
    rw [moduleRank_def,
      (TensorProduct.AlgebraTensorModule.rid (Poly K n) (RatFunc K n) (RatFunc K n)).finrank_eq,
      Module.finrank_self]
  omega

/-- Every nonzero `Poly K n`-submodule of `Witt K n` has nonzero rank. -/
theorem moduleRank_ne_zero_of_ne_bot {N : Submodule (Poly K n) (Witt K n)} (hN : N ≠ ⊥) :
    moduleRank (K := K) n N ≠ 0 :=
  (moduleRank_pos_of_ne_bot hN).ne'

/-- A `Poly K n`-submodule of `Witt K n` has rank `0` if and only if it is `⊥`. -/
theorem moduleRank_eq_zero_iff {N : Submodule (Poly K n) (Witt K n)} :
    moduleRank (K := K) n N = 0 ↔ N = ⊥ :=
  ⟨fun h => by_contra fun hne => (moduleRank_ne_zero_of_ne_bot hne) h, fun h => by
    subst h; exact moduleRank_bot _⟩

/-- A subset `S ⊆ Witt K n` has rank `0` if and only if `S ⊆ {0}`. -/
theorem subsetRank_eq_zero_iff {S : Set (Witt K n)} :
    subsetRank (K := K) n S = 0 ↔ S ⊆ {0} := by
  rw [subsetRank_def, moduleRank_eq_zero_iff, Submodule.span_eq_bot]
  exact ⟨fun h x hx => Set.mem_singleton_iff.mpr (h x hx),
    fun h x hx => Set.mem_singleton_iff.mp (h hx)⟩

/-- A subset `S ⊆ Witt K n` containing a nonzero derivation has strictly positive rank. -/
theorem subsetRank_pos_of_exists_ne_zero {S : Set (Witt K n)} (hS : ∃ D ∈ S, D ≠ 0) :
    0 < subsetRank (K := K) n S := by
  obtain ⟨D, hDS, hD0⟩ := hS
  rw [Nat.pos_iff_ne_zero, ne_eq, subsetRank_eq_zero_iff]
  intro hsub
  exact hD0 (Set.mem_singleton_iff.mp (hsub hDS))

end FlatnessAndExactness

section NoetherianAndIdealMul

/-- Over any Noetherian ring $K$, $W_n(K)$ is a Noetherian $P_n$-module. -/
theorem witt_isNoetherian (K : Type*) [CommRing K] [IsNoetherianRing K] (n : ℕ) :
    IsNoetherian (Poly K n) (Witt K n) := by
  have : Module.Finite (Poly K n) (Witt K n) :=
    Module.Finite.equiv (wittBasis K n).equivFun.symm
  exact isNoetherian_of_isNoetherianRing_of_finite (Poly K n) (Witt K n)

/-- Every polynomial Lie subalgebra of $W_n(K)$ over a Noetherian ring $K$ is finitely generated
as a $P_n$-module. -/
theorem fg_of_isPolynomialSubalgebra {K : Type*} [CommRing K] [IsNoetherianRing K] {n : ℕ}
    (L : LieSubalgebra K (Witt K n)) (hL : IsPolynomialSubalgebra L) :
    (polySubmodule L hL).FG :=
  (witt_isNoetherian K n).noetherian (polySubmodule L hL)

/-- The $P_n$-submodule $I S = \{\sum h_i D_i \mid h_i \in I, D_i \in S\} \le W_n(K)$ generated
by products of an ideal $I \trianglelefteq P_n$ with a subset $S \subseteq W_n(K)$. -/
noncomputable def idealMulSubmodule {K : Type*} [CommRing K] {n : ℕ}
    (I : Ideal (Poly K n)) (S : Set (Witt K n)) : Submodule (Poly K n) (Witt K n) :=
  I • Submodule.span (Poly K n) S

/-- Definitional unfolding of `idealMulSubmodule`. -/
theorem idealMulSubmodule_def {K : Type*} [CommRing K] {n : ℕ}
    (I : Ideal (Poly K n)) (S : Set (Witt K n)) :
    idealMulSubmodule I S = I • Submodule.span (Poly K n) S := by
  rw [idealMulSubmodule]

/-- `idealMulSubmodule I S` equals the `Poly K n`-span of all products `f • D` with `f ∈ I`
and `D ∈ S`. -/
theorem idealMulSubmodule_eq_span {K : Type*} [CommRing K] {n : ℕ}
    (I : Ideal (Poly K n)) (S : Set (Witt K n)) :
    idealMulSubmodule I S =
      Submodule.span (Poly K n) {x : Witt K n | ∃ f ∈ I, ∃ D ∈ S, f • D = x} := by
  rw [idealMulSubmodule_def, ← I.span_eq, Submodule.span_smul_span, I.span_eq]
  congr 1

/-- Any product `f • D` with `f ∈ I` and `D ∈ S` belongs to `idealMulSubmodule I S`. -/
theorem smul_mem_idealMulSubmodule {K : Type*} [CommRing K] {n : ℕ}
    {I : Ideal (Poly K n)} {S : Set (Witt K n)} {f : Poly K n} {D : Witt K n}
    (hf : f ∈ I) (hD : D ∈ S) :
    f • D ∈ idealMulSubmodule I S :=
  Submodule.smul_mem_smul hf (Submodule.subset_span hD)

/-- If every `f ∈ I` sends every `D ∈ S` into a `Poly K n`-submodule `N`, then
`idealMulSubmodule I S ≤ N`. -/
theorem idealMulSubmodule_le_of_smul_mem {K : Type*} [CommRing K] {n : ℕ}
    {I : Ideal (Poly K n)} {S : Set (Witt K n)} {N : Submodule (Poly K n) (Witt K n)}
    (h : ∀ f ∈ I, ∀ D ∈ S, f • D ∈ N) :
    idealMulSubmodule I S ≤ N := by
  rw [idealMulSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨f, hf, D, hD, rfl⟩
  exact h f hf D hD

variable {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}

/-- Multiplying a `Poly K n`-submodule `N` by a nonzero ideal `I ≠ ⊥` preserves `moduleRank`. -/
theorem moduleRank_ideal_smul {M : Type*} [AddCommGroup M] [Module (Poly K n) M]
    {I : Ideal (Poly K n)} (hI : I ≠ ⊥) (N : Submodule (Poly K n) M) :
    moduleRank (K := K) n (I • N : Submodule (Poly K n) M) = moduleRank (K := K) n N := by
  let ι : ↥(I • N) →ₗ[Poly K n] ↥N := Submodule.inclusion Submodule.smul_le_right
  let f : RatFunc K n ⊗[Poly K n] ↥(I • N) →ₗ[RatFunc K n] RatFunc K n ⊗[Poly K n] ↥N :=
    ι.baseChange (RatFunc K n)
  have : Module.Flat (Poly K n) (RatFunc K n) :=
    IsLocalization.flat (RatFunc K n) (nonZeroDivisors (Poly K n))
  have hinj : Function.Injective f := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap ι (Submodule.inclusion_injective _)
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let u : RatFunc K n := algebraMap (Poly K n) (RatFunc K n) g
  have hu : u ≠ 0 := by
    have hinjMap := IsFractionRing.injective (Poly K n) (RatFunc K n)
    simpa [u, map_zero] using hinjMap.ne hg0
  have hsurj : Function.Surjective f := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r y =>
      refine ⟨(r * u⁻¹) ⊗ₜ[Poly K n] ⟨g • y.1, Submodule.smul_mem_smul hgI y.2⟩, ?_⟩
      simp only [f, LinearMap.baseChange_tmul]
      have hι : ι ⟨g • y.1, Submodule.smul_mem_smul hgI y.2⟩ = g • y := Subtype.ext rfl
      rw [hι, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      change (u * (r * u⁻¹)) ⊗ₜ[Poly K n] y = r ⊗ₜ[Poly K n] y
      rw [mul_left_comm, mul_inv_cancel₀ hu, mul_one]
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add f x' y'⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq

/-- Multiplying a subset `S ⊆ Witt K n` by a nonzero ideal `I ≠ ⊥` preserves rank:
`moduleRank n (idealMulSubmodule I S) = subsetRank n S`. -/
theorem moduleRank_idealMulSubmodule {I : Ideal (Poly K n)} (hI : I ≠ ⊥) (S : Set (Witt K n)) :
    moduleRank (K := K) n (idealMulSubmodule I S) = subsetRank (K := K) n S := by
  rw [idealMulSubmodule_def, subsetRank_def]
  exact moduleRank_ideal_smul hI (Submodule.span (Poly K n) S)

/-- If a `Poly K n`-submodule `N ≤ Witt K n` has full rank `n`, then there exists a nonzero
polynomial `h : Poly K n` such that `h • D ∈ N` for all `D : Witt K n`. -/
theorem exists_nonzero_smul_witt_le_of_moduleRank_eq {N : Submodule (Poly K n) (Witt K n)}
    (hN : moduleRank (K := K) n N = n) :
    ∃ h : Poly K n, h ≠ 0 ∧ ∀ D : Witt K n, h • D ∈ N := by
  have hquot_rank : moduleRank (K := K) n (Witt K n ⧸ N) = 0 := by
    have hadd := moduleRank_add_witt_quotient (K := K) (n := n) N
    omega
  have := finite_tensorProduct_witt K n
  have hfin_quot : Module.Finite (RatFunc K n) (RatFunc K n ⊗[Poly K n] (Witt K n ⧸ N)) :=
    Module.Finite.of_surjective (N.mkQ.baseChange (RatFunc K n))
      (LinearMap.baseChange_surjective (RatFunc K n) (Submodule.mkQ_surjective N))
  have hsub : Subsingleton (RatFunc K n ⊗[Poly K n] (Witt K n ⧸ N)) :=
    Module.finrank_zero_iff.mp hquot_rank
  have hcoord : ∀ i : Fin n,
      ∃ hᵢ : Poly K n, hᵢ ≠ 0 ∧ hᵢ • (MvPolynomial.pderiv i : Witt K n) ∈ N := by
    intro i
    have heq : TensorProduct.mk (Poly K n) (RatFunc K n) (Witt K n ⧸ N) 1
          (N.mkQ (MvPolynomial.pderiv i : Witt K n)) =
        TensorProduct.mk (Poly K n) (RatFunc K n) (Witt K n ⧸ N) 1 0 :=
      Subsingleton.elim _ _
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors (Poly K n)) heq
    refine ⟨s.1, nonZeroDivisors.ne_zero s.2, ?_⟩
    rw [Submonoid.smul_def, smul_zero, ← map_smul] at hs
    exact (Submodule.Quotient.mk_eq_zero N).mp hs
  choose f hf0 hfN using hcoord
  refine ⟨∏ i : Fin n, f i, Finset.prod_ne_zero_iff.mpr fun i _ => hf0 i, fun D => ?_⟩
  rw [← sum_smul_pderiv D, Finset.smul_sum]
  refine N.sum_mem fun i _ => ?_
  rw [smul_comm]
  refine N.smul_mem (D (X i)) ?_
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  rw [hq, mul_comm, mul_smul]
  exact N.smul_mem q (hfN i)

/-- For any nonzero ideal `I` of `Poly K n`, `I • (⊤ : Submodule (Poly K n) (Witt K n))` has
rank `n`. -/
theorem moduleRank_ideal_smul_top {I : Ideal (Poly K n)} (hI : I ≠ ⊥) :
    moduleRank (K := K) n ↥(I • (⊤ : Submodule (Poly K n) (Witt K n))) = n := by
  rw [moduleRank_ideal_smul hI (⊤ : Submodule (Poly K n) (Witt K n)), moduleRank_top,
    moduleRank_witt]

end NoetherianAndIdealMul

end Papers.arxiv_2602_19601
