module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "Weakly Q-ideals of
   commutative rings", arXiv:2606.08055, https://arxiv.org/abs/2606.08055v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Jacobson.Radical

/-!
# Weakly $Q$-Ideals: Core Definitions, Unifying Bridges, and Basic Examples

This module introduces the foundational ideal predicates and zero-divisor set from Mahdi
Anbarloei, *Weakly $Q$-ideals of commutative rings* (`arXiv:2606.08055`):

- `IsWeaklyPrime`, `IsWeaklyPrimary`, `IsWeaklyJIdeal`, `IsWeaklyNIdeal`, `IsQIdeal`,
  `IsQuasiPrime`, and `IsWeaklyQIdeal`, together with `*_def`, `*_iff`, dot-notation projection
  APIs, improper-ideal exclusions, and zero-ideal instances.
- `idealZeroDivisors`, representing the relative zero-divisor set
  $Z_I(A) = \{a \in A \mid \exists s \notin I,\; a s \in I\}$ and bridging
  `idealZeroDivisors ⊥ = Ring.zeroDivisors A`.
- Exact unifying bridges identifying `IsWeaklyPrime I` with `IsWeaklyQIdeal I I`,
  `IsWeaklyPrimary I` with `IsWeaklyQIdeal I.radical I` and `Submodule.IsWeaklyPrimary`,
  `IsWeaklyJIdeal I` with `IsWeaklyQIdeal (Ring.jacobson A) I`, `IsWeaklyNIdeal I` with
  `IsWeaklyQIdeal (nilradical A) I`, and `IsQuasiPrime I` with `I.radical.IsPrime`, as well as
  transfer along ring equivalences `A ≃+* B`.
- Containment `I ≤ Q` for every weakly $Q$-ideal (and $Q$-ideal) $I$, together with the separating
  example `(⊥ : Ideal (ZMod 30))` with respect to `Ideal.span {(15 : ZMod 30)}`.

## Main declarations

- `Papers.arxiv_2606_08055.IsWeaklyPrime`, `Papers.arxiv_2606_08055.IsWeaklyPrimary`,
  `Papers.arxiv_2606_08055.IsWeaklyJIdeal`, `Papers.arxiv_2606_08055.IsWeaklyNIdeal`,
  `Papers.arxiv_2606_08055.IsQIdeal`, `Papers.arxiv_2606_08055.IsQuasiPrime`,
  `Papers.arxiv_2606_08055.IsWeaklyQIdeal`, `Papers.arxiv_2606_08055.idealZeroDivisors`:
  core definitions and full `*_def`/`*_iff` and dot-notation APIs.
- `Papers.arxiv_2606_08055.isWeaklyPrime_iff_isWeaklyQIdeal_self`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_bot_iff`,
  `Papers.arxiv_2606_08055.isWeaklyPrimary_iff_submodule`,
  `Papers.arxiv_2606_08055.isWeaklyPrimary_iff_isWeaklyQIdeal_radical`,
  `Papers.arxiv_2606_08055.isWeaklyJIdeal_iff_isWeaklyQIdeal_jacobson`,
  `Papers.arxiv_2606_08055.isWeaklyNIdeal_iff_isWeaklyQIdeal_nilradical`,
  `Papers.arxiv_2606_08055.isQuasiPrime_iff_isPrime_radical`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_map_ringEquiv_iff`,
  `Papers.arxiv_2606_08055.isQIdeal_map_ringEquiv_iff`:
  unifying characterizations and isomorphism invariance.
- `Papers.arxiv_2606_08055.IsWeaklyQIdeal.le`, `Papers.arxiv_2606_08055.IsQIdeal.le`:
  containment $I \le Q$.
- `Papers.arxiv_2606_08055.isWeaklyQIdeal_bot_zmod_thirty`,
  `Papers.arxiv_2606_08055.not_isQIdeal_bot_zmod_thirty`:
  separating witness in $\mathbb{Z}/30\mathbb{Z}$.

## Source correspondence

From `wQideals.tex`:

- Section 1 (Introduction, lines 86–94): `IsWeaklyPrime`, `IsWeaklyPrimary`, `IsWeaklyJIdeal`,
  `IsWeaklyNIdeal`, `IsQIdeal`, and unifying bridges to `IsWeaklyQIdeal`.
- Section 2, Definition 2.1 (lines 113–115): `IsWeaklyQIdeal`.
- Section 2, Example 2.2 (lines 117–119): `isWeaklyQIdeal_bot_zmod_thirty`,
  `not_isQIdeal_bot_zmod_thirty`.
- Section 2, Proposition `\label{1}` (lines 120–125): `IsWeaklyQIdeal.le`, `IsQIdeal.le`.
- Section 2, Proposition (line 176): `IsQuasiPrime`, `isQuasiPrime_iff_isPrime_radical`.
- Section 2 (line 220): `idealZeroDivisors`, `subset_idealZeroDivisors_of_ne_top`,
  `idealZeroDivisors_bot_eq_zeroDivisors`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08055

section IdealPredicates

variable {A : Type*} [CommRing A]

/-! ### Weakly prime ideals -/

/-- A proper ideal $I$ of a commutative ring $A$ is *weakly prime* if whenever $0 \neq x y \in I$
for $x, y \in A$, either $x \in I$ or $y \in I$. -/
def IsWeaklyPrime (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ I

/-- Definitional unfolding of `IsWeaklyPrime`. -/
theorem isWeaklyPrime_def {I : Ideal A} :
    IsWeaklyPrime I = (I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ I) :=
  rfl

/-- Characterization of `IsWeaklyPrime`. -/
theorem isWeaklyPrime_iff {I : Ideal A} :
    IsWeaklyPrime I ↔ I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ I :=
  Iff.rfl

/-- A weakly prime ideal is proper. -/
theorem IsWeaklyPrime.ne_top {I : Ideal A} (hI : IsWeaklyPrime I) : I ≠ ⊤ :=
  hI.1

/-- If $0 \neq x y \in I$ for a weakly prime ideal $I$, then $x \in I$ or $y \in I$. -/
theorem IsWeaklyPrime.mem_or_mem {I : Ideal A} (hI : IsWeaklyPrime I) {x y : A}
    (hne : x * y ≠ 0) (hxy : x * y ∈ I) : x ∈ I ∨ y ∈ I :=
  hI.2 hne hxy

/-- The unit ideal $\top$ is never weakly prime. -/
@[simp]
theorem not_isWeaklyPrime_top : ¬ IsWeaklyPrime (⊤ : Ideal A) :=
  fun h ↦ h.ne_top rfl

/-- In any nontrivial commutative ring, the zero ideal $\bot$ is weakly prime. -/
@[simp]
theorem isWeaklyPrime_bot [Nontrivial A] : IsWeaklyPrime (⊥ : Ideal A) :=
  ⟨bot_ne_top, fun {_ _} hne hmem ↦ (hne ((Submodule.mem_bot A).mp hmem)).elim⟩

/-! ### Weakly primary ideals -/

/-- A proper ideal $I$ of a commutative ring $A$ is *weakly primary* if whenever $0 \neq x y \in I$
for $x, y \in A$, either $x \in I$ or $y \in \sqrt{I}$. -/
def IsWeaklyPrimary (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ I.radical

/-- Definitional unfolding of `IsWeaklyPrimary`. -/
theorem isWeaklyPrimary_def {I : Ideal A} :
    IsWeaklyPrimary I = (I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ I.radical) :=
  rfl

/-- Characterization of `IsWeaklyPrimary`. -/
theorem isWeaklyPrimary_iff {I : Ideal A} :
    IsWeaklyPrimary I ↔ I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ I.radical :=
  Iff.rfl

/-- A weakly primary ideal is proper. -/
theorem IsWeaklyPrimary.ne_top {I : Ideal A} (hI : IsWeaklyPrimary I) : I ≠ ⊤ :=
  hI.1

/-- If $0 \neq x y \in I$ for a weakly primary ideal $I$, then $x \in I$ or $y \in \sqrt{I}$. -/
theorem IsWeaklyPrimary.mem_or_mem {I : Ideal A} (hI : IsWeaklyPrimary I) {x y : A}
    (hne : x * y ≠ 0) (hxy : x * y ∈ I) : x ∈ I ∨ y ∈ I.radical :=
  hI.2 hne hxy

/-- The unit ideal $\top$ is never weakly primary. -/
@[simp]
theorem not_isWeaklyPrimary_top : ¬ IsWeaklyPrimary (⊤ : Ideal A) :=
  fun h ↦ h.ne_top rfl

/-- In any nontrivial commutative ring, the zero ideal $\bot$ is weakly primary. -/
@[simp]
theorem isWeaklyPrimary_bot [Nontrivial A] : IsWeaklyPrimary (⊥ : Ideal A) :=
  ⟨bot_ne_top, fun {_ _} hne hmem ↦ (hne ((Submodule.mem_bot A).mp hmem)).elim⟩

/-! ### Weakly $J$-ideals -/

/-- A proper ideal $I$ of a commutative ring $A$ is a *weakly $J$-ideal* if whenever
$0 \neq x y \in I$ for $x, y \in A$ and $x \notin J(A)$, we have $y \in I$. -/
def IsWeaklyJIdeal (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∉ Ring.jacobson A → y ∈ I

/-- Definitional unfolding of `IsWeaklyJIdeal`. -/
theorem isWeaklyJIdeal_def {I : Ideal A} :
    IsWeaklyJIdeal I =
      (I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∉ Ring.jacobson A → y ∈ I) :=
  rfl

/-- Characterization of `IsWeaklyJIdeal`. -/
theorem isWeaklyJIdeal_iff {I : Ideal A} :
    IsWeaklyJIdeal I ↔
      I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∉ Ring.jacobson A → y ∈ I :=
  Iff.rfl

/-- A weakly $J$-ideal is proper. -/
theorem IsWeaklyJIdeal.ne_top {I : Ideal A} (hI : IsWeaklyJIdeal I) : I ≠ ⊤ :=
  hI.1

/-- If $0 \neq x y \in I$ for a weakly $J$-ideal $I$ and $x \notin J(A)$, then $y \in I$. -/
theorem IsWeaklyJIdeal.mem_of_mul_mem {I : Ideal A} (hI : IsWeaklyJIdeal I) {x y : A}
    (hne : x * y ≠ 0) (hxy : x * y ∈ I) (hx : x ∉ Ring.jacobson A) : y ∈ I :=
  hI.2 hne hxy hx

/-- The unit ideal $\top$ is never a weakly $J$-ideal. -/
@[simp]
theorem not_isWeaklyJIdeal_top : ¬ IsWeaklyJIdeal (⊤ : Ideal A) :=
  fun h ↦ h.ne_top rfl

/-- In any nontrivial commutative ring, the zero ideal $\bot$ is a weakly $J$-ideal. -/
@[simp]
theorem isWeaklyJIdeal_bot [Nontrivial A] : IsWeaklyJIdeal (⊥ : Ideal A) :=
  ⟨bot_ne_top, fun {_ _} hne hmem _ ↦ (hne ((Submodule.mem_bot A).mp hmem)).elim⟩

/-! ### Weakly $n$-ideals -/

/-- A proper ideal $I$ of a commutative ring $A$ is a *weakly $n$-ideal* if whenever
$0 \neq x y \in I$ for $x, y \in A$, either $x \in I$ or $y \in \mathrm{N}(A)$. -/
def IsWeaklyNIdeal (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ nilradical A

/-- Definitional unfolding of `IsWeaklyNIdeal`. -/
theorem isWeaklyNIdeal_def {I : Ideal A} :
    IsWeaklyNIdeal I = (I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ nilradical A) :=
  rfl

/-- Characterization of `IsWeaklyNIdeal`. -/
theorem isWeaklyNIdeal_iff {I : Ideal A} :
    IsWeaklyNIdeal I ↔ I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∈ I ∨ y ∈ nilradical A :=
  Iff.rfl

/-- A weakly $n$-ideal is proper. -/
theorem IsWeaklyNIdeal.ne_top {I : Ideal A} (hI : IsWeaklyNIdeal I) : I ≠ ⊤ :=
  hI.1

/-- If $0 \neq x y \in I$ for a weakly $n$-ideal $I$, then $x \in I$ or $y \in \mathrm{N}(A)$. -/
theorem IsWeaklyNIdeal.mem_or_mem {I : Ideal A} (hI : IsWeaklyNIdeal I) {x y : A}
    (hne : x * y ≠ 0) (hxy : x * y ∈ I) : x ∈ I ∨ y ∈ nilradical A :=
  hI.2 hne hxy

/-- The unit ideal $\top$ is never a weakly $n$-ideal. -/
@[simp]
theorem not_isWeaklyNIdeal_top : ¬ IsWeaklyNIdeal (⊤ : Ideal A) :=
  fun h ↦ h.ne_top rfl

/-- In any nontrivial commutative ring, the zero ideal $\bot$ is a weakly $n$-ideal. -/
@[simp]
theorem isWeaklyNIdeal_bot [Nontrivial A] : IsWeaklyNIdeal (⊥ : Ideal A) :=
  ⟨bot_ne_top, fun {_ _} hne hmem ↦ (hne ((Submodule.mem_bot A).mp hmem)).elim⟩

/-! ### $Q$-ideals and quasi-prime ideals -/

/-- Given an ideal $Q$ of a commutative ring $A$, a proper ideal $I$ of $A$ is a *$Q$-ideal* if
whenever $x y \in I$ for $x, y \in A$ and $x \notin Q$, we have $y \in I$. -/
def IsQIdeal (Q I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ∈ I → x ∉ Q → y ∈ I

/-- Definitional unfolding of `IsQIdeal`. -/
theorem isQIdeal_def {Q I : Ideal A} :
    IsQIdeal Q I = (I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ∈ I → x ∉ Q → y ∈ I) :=
  rfl

/-- Characterization of `IsQIdeal`. -/
theorem isQIdeal_iff {Q I : Ideal A} :
    IsQIdeal Q I ↔ I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ∈ I → x ∉ Q → y ∈ I :=
  Iff.rfl

/-- A $Q$-ideal is proper. -/
theorem IsQIdeal.ne_top {Q I : Ideal A} (hI : IsQIdeal Q I) : I ≠ ⊤ :=
  hI.1

/-- If $x y \in I$ for a $Q$-ideal $I$ and $x \notin Q$, then $y \in I$. -/
theorem IsQIdeal.mem_of_mul_mem {Q I : Ideal A} (hI : IsQIdeal Q I) {x y : A}
    (hxy : x * y ∈ I) (hx : x ∉ Q) : y ∈ I :=
  hI.2 hxy hx

/-- The unit ideal $\top$ is never a $Q$-ideal. -/
@[simp]
theorem not_isQIdeal_top {Q : Ideal A} : ¬ IsQIdeal Q ⊤ :=
  fun h ↦ h.ne_top rfl

/-- Every proper ideal $I$ is a $\top$-ideal. -/
theorem isQIdeal_top_left {I : Ideal A} (hI : I ≠ ⊤) : IsQIdeal ⊤ I :=
  ⟨hI, fun {_ _} _ hx ↦ (hx Submodule.mem_top).elim⟩

/-- A proper ideal $I$ of a commutative ring $A$ is *quasi-prime* if whenever $x y \in I$ for
$x, y \in A$, either $x \in \sqrt{I}$ or $y \in \sqrt{I}$. -/
def IsQuasiPrime (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ∈ I → x ∈ I.radical ∨ y ∈ I.radical

/-- Definitional unfolding of `IsQuasiPrime`. -/
theorem isQuasiPrime_def {I : Ideal A} :
    IsQuasiPrime I = (I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ∈ I → x ∈ I.radical ∨ y ∈ I.radical) :=
  rfl

/-- Characterization of `IsQuasiPrime`. -/
theorem isQuasiPrime_iff {I : Ideal A} :
    IsQuasiPrime I ↔ I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ∈ I → x ∈ I.radical ∨ y ∈ I.radical :=
  Iff.rfl

/-- A quasi-prime ideal is proper. -/
theorem IsQuasiPrime.ne_top {I : Ideal A} (hI : IsQuasiPrime I) : I ≠ ⊤ :=
  hI.1

/-- If $x y \in I$ for a quasi-prime ideal $I$, then $x \in \sqrt{I}$ or $y \in \sqrt{I}$. -/
theorem IsQuasiPrime.mem_or_mem {I : Ideal A} (hI : IsQuasiPrime I) {x y : A}
    (hxy : x * y ∈ I) : x ∈ I.radical ∨ y ∈ I.radical :=
  hI.2 hxy

/-- The unit ideal $\top$ is never quasi-prime. -/
@[simp]
theorem not_isQuasiPrime_top : ¬ IsQuasiPrime (⊤ : Ideal A) :=
  fun h ↦ h.ne_top rfl

/-! ### Weakly $Q$-ideals -/

/-- Given an ideal $Q$ of a commutative ring $A$, a proper ideal $I$ of $A$ is a
*weakly $Q$-ideal* if whenever $0 \neq x y \in I$ for $x, y \in A$ and $x \notin Q$, we have
$y \in I$. -/
def IsWeaklyQIdeal (Q I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∉ Q → y ∈ I

/-- Definitional unfolding of `IsWeaklyQIdeal`. -/
theorem isWeaklyQIdeal_def {Q I : Ideal A} :
    IsWeaklyQIdeal Q I = (I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∉ Q → y ∈ I) :=
  rfl

/-- Characterization of `IsWeaklyQIdeal`. -/
theorem isWeaklyQIdeal_iff {Q I : Ideal A} :
    IsWeaklyQIdeal Q I ↔ I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, x * y ≠ 0 → x * y ∈ I → x ∉ Q → y ∈ I :=
  Iff.rfl

/-- A weakly $Q$-ideal is proper. -/
theorem IsWeaklyQIdeal.ne_top {Q I : Ideal A} (hI : IsWeaklyQIdeal Q I) : I ≠ ⊤ :=
  hI.1

/-- If $0 \neq x y \in I$ for a weakly $Q$-ideal $I$ and $x \notin Q$, then $y \in I$. -/
theorem IsWeaklyQIdeal.mem_of_mul_mem {Q I : Ideal A} (hI : IsWeaklyQIdeal Q I) {x y : A}
    (hne : x * y ≠ 0) (hxy : x * y ∈ I) (hx : x ∉ Q) : y ∈ I :=
  hI.2 hne hxy hx

/-- Every $Q$-ideal is a weakly $Q$-ideal. -/
theorem IsQIdeal.isWeaklyQIdeal {Q I : Ideal A} (hI : IsQIdeal Q I) : IsWeaklyQIdeal Q I :=
  ⟨hI.ne_top, fun {_ _} _ hxy hx ↦ hI.mem_of_mul_mem hxy hx⟩

/-- Weakly $Q$-ideals are monotone in the ambient ideal $Q$. -/
theorem IsWeaklyQIdeal.mono_left {Q₁ Q₂ I : Ideal A} (hQ : Q₁ ≤ Q₂)
    (hI : IsWeaklyQIdeal Q₁ I) : IsWeaklyQIdeal Q₂ I :=
  ⟨hI.ne_top, fun {_ _} hne hxy hx ↦ hI.mem_of_mul_mem hne hxy fun h1 ↦ hx (hQ h1)⟩

/-- The unit ideal $\top$ is never a weakly $Q$-ideal. -/
@[simp]
theorem not_isWeaklyQIdeal_top {Q : Ideal A} : ¬ IsWeaklyQIdeal Q ⊤ :=
  fun h ↦ h.ne_top rfl

/-- In any nontrivial commutative ring, the zero ideal $\bot$ is a weakly $Q$-ideal for every
ideal $Q$. -/
@[simp]
theorem isWeaklyQIdeal_bot [Nontrivial A] {Q : Ideal A} : IsWeaklyQIdeal Q ⊥ :=
  ⟨bot_ne_top, fun {_ _} hne hmem _ ↦ (hne ((Submodule.mem_bot A).mp hmem)).elim⟩

/-- Every proper ideal $I$ is a weakly $\top$-ideal. -/
theorem isWeaklyQIdeal_top_left {I : Ideal A} (hI : I ≠ ⊤) : IsWeaklyQIdeal ⊤ I :=
  ⟨hI, fun {_ _} _ _ hx ↦ (hx Submodule.mem_top).elim⟩

/-- If $I$ is a weakly $Q$-ideal of $A$, then $I \le Q$. -/
theorem IsWeaklyQIdeal.le {Q I : Ideal A} (h : IsWeaklyQIdeal Q I) : I ≤ Q := by
  intro x hxI
  by_contra hxQ
  have hx0 : x ≠ 0 := fun h0 ↦ hxQ (h0 ▸ Q.zero_mem)
  have h1 : (1 : A) ∈ I := h.mem_of_mul_mem (by simpa using hx0) (by simpa using hxI) hxQ
  exact h.ne_top ((Ideal.eq_top_iff_one I).mpr h1)

/-- If $I$ is a $Q$-ideal of $A$, then $I \le Q$. -/
theorem IsQIdeal.le {Q I : Ideal A} (h : IsQIdeal Q I) : I ≤ Q :=
  h.isWeaklyQIdeal.le

/-! ### Relative zero-divisor set $Z_I(A)$ -/

/-- The set $Z_I(A) = \{a \in A \mid \exists s \notin I,\; a s \in I\}$ of zero divisors modulo
an ideal $I$ of $A$. -/
def idealZeroDivisors (I : Ideal A) : Set A :=
  {a : A | ∃ s ∉ I, a * s ∈ I}

/-- Definitional unfolding of `idealZeroDivisors`. -/
theorem idealZeroDivisors_def (I : Ideal A) :
    idealZeroDivisors I = {a : A | ∃ s ∉ I, a * s ∈ I} :=
  rfl

/-- Membership characterization for `idealZeroDivisors`. -/
@[simp, grind =]
theorem mem_idealZeroDivisors_iff {I : Ideal A} {a : A} :
    a ∈ idealZeroDivisors I ↔ ∃ s ∉ I, a * s ∈ I :=
  Iff.rfl

/-- Every proper ideal $I$ is contained in $Z_I(A)$. -/
theorem subset_idealZeroDivisors_of_ne_top {I : Ideal A} (hI : I ≠ ⊤) :
    (I : Set A) ⊆ idealZeroDivisors I :=
  fun a ha ↦ ⟨1, (Ideal.ne_top_iff_one I).mp hI, by simpa using ha⟩

/-- The zero-divisor set $Z_\bot(A)$ modulo the zero ideal equals `Ring.zeroDivisors A`. -/
theorem idealZeroDivisors_bot_eq_zeroDivisors :
    idealZeroDivisors (⊥ : Ideal A) = Ring.zeroDivisors A := by
  ext a
  simp [Submodule.mem_bot]

/-! ### Unifying bridges and RingEquiv transfers -/

/-- An ideal $I$ is weakly prime if and only if it is a weakly $I$-ideal. -/
theorem isWeaklyPrime_iff_isWeaklyQIdeal_self {I : Ideal A} :
    IsWeaklyPrime I ↔ IsWeaklyQIdeal I I := by
  simp only [isWeaklyPrime_iff, isWeaklyQIdeal_iff, or_iff_not_imp_left]

/-- An ideal $I$ is a weakly $\bot$-ideal if and only if $A$ is nontrivial and $I = \bot$. -/
theorem isWeaklyQIdeal_bot_iff {I : Ideal A} :
    IsWeaklyQIdeal (⊥ : Ideal A) I ↔ Nontrivial A ∧ I = ⊥ := by
  refine ⟨fun h ↦ ⟨?_, le_bot_iff.mp h.le⟩, ?_⟩
  · exact ⟨⟨1, 0, fun h10 ↦ h.ne_top ((Ideal.eq_top_iff_one I).mpr
      (h10.symm ▸ I.zero_mem))⟩⟩
  · rintro ⟨hnt, rfl⟩
    exact @isWeaklyQIdeal_bot A _ hnt ⊥

/-- A proper nonzero prime ideal (such as $\langle 2 \rangle \le \mathbb{Z}$) is weakly prime
without being a weakly $\bot$-ideal. -/
theorem exists_isWeaklyPrime_not_isWeaklyQIdeal_bot :
    ∃ I : Ideal ℤ, IsWeaklyPrime I ∧ ¬ IsWeaklyQIdeal (⊥ : Ideal ℤ) I := by
  refine ⟨Ideal.span {2}, ⟨?_, fun {x y} _ hxy ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide
  · simp only [Ideal.mem_span_singleton, Int.dvd_iff_emod_eq_zero] at hxy ⊢
    rw [Int.mul_emod] at hxy
    rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
      rcases Int.emod_two_eq_zero_or_one y with hy | hy <;> simp_all
  · have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h.le (Ideal.subset_span rfl)
    rw [Submodule.mem_bot] at h2
    omega

/-- An ideal $I$ of $A$ is weakly primary if and only if $I$, viewed as an $A$-submodule of $A$,
is weakly primary in the sense of `Submodule.IsWeaklyPrimary`. -/
theorem isWeaklyPrimary_iff_submodule {I : Ideal A} :
    IsWeaklyPrimary I ↔ Submodule.IsWeaklyPrimary (I : Submodule A A) := by
  rw [isWeaklyPrimary_iff, Submodule.isWeaklyPrimary_iff, Submodule.colon_univ]
  refine and_congr Iff.rfl ⟨fun h r x hne hmem ↦ ?_, fun h x y hne hmem ↦ ?_⟩
  · rw [smul_eq_mul, mul_comm] at hne hmem
    exact h hne hmem
  · exact h (r := y) (x := x) (by rwa [smul_eq_mul, mul_comm]) (by rwa [smul_eq_mul, mul_comm])

/-- An ideal $I$ is weakly primary if and only if it is a weakly $\sqrt{I}$-ideal. -/
theorem isWeaklyPrimary_iff_isWeaklyQIdeal_radical {I : Ideal A} :
    IsWeaklyPrimary I ↔ IsWeaklyQIdeal I.radical I := by
  rw [isWeaklyPrimary_iff, isWeaklyQIdeal_iff]
  refine and_congr Iff.rfl ⟨fun h x y hne hmem hx ↦ ?_, fun h x y hne hmem ↦ ?_⟩
  · exact (h (mul_comm y x ▸ hne) (mul_comm y x ▸ hmem)).resolve_right hx
  · exact or_iff_not_imp_right.mpr fun hy ↦ h (mul_comm y x ▸ hne) (mul_comm y x ▸ hmem) hy

/-- An ideal $I$ is a weakly $J$-ideal if and only if it is a weakly $J(A)$-ideal. -/
theorem isWeaklyJIdeal_iff_isWeaklyQIdeal_jacobson {I : Ideal A} :
    IsWeaklyJIdeal I ↔ IsWeaklyQIdeal (Ring.jacobson A) I :=
  Iff.rfl

/-- An ideal $I$ is a weakly $n$-ideal if and only if it is a weakly $\mathrm{N}(A)$-ideal. -/
theorem isWeaklyNIdeal_iff_isWeaklyQIdeal_nilradical {I : Ideal A} :
    IsWeaklyNIdeal I ↔ IsWeaklyQIdeal (nilradical A) I := by
  rw [isWeaklyNIdeal_iff, isWeaklyQIdeal_iff]
  refine and_congr Iff.rfl ⟨fun h x y hne hmem hx ↦ ?_, fun h x y hne hmem ↦ ?_⟩
  · exact (h (mul_comm y x ▸ hne) (mul_comm y x ▸ hmem)).resolve_right hx
  · exact or_iff_not_imp_right.mpr fun hy ↦ h (mul_comm y x ▸ hne) (mul_comm y x ▸ hmem) hy

/-- An ideal $I$ is quasi-prime if and only if its radical $\sqrt{I}$ is a prime ideal. -/
theorem isQuasiPrime_iff_isPrime_radical {I : Ideal A} :
    IsQuasiPrime I ↔ I.radical.IsPrime := by
  simp only [isQuasiPrime_iff, Ideal.isPrime_iff, ne_eq, Ideal.radical_eq_top]
  refine and_congr Iff.rfl ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hxy
    rw [mul_pow] at hn
    exact (h hn).imp Ideal.mem_radical_of_pow_mem Ideal.mem_radical_of_pow_mem
  · exact h (Ideal.le_radical hxy)

/-- Pushing forward ideals along a ring equivalence preserves and reflects the weakly $Q$-ideal
property. -/
@[simp, grind =]
theorem isWeaklyQIdeal_map_ringEquiv_iff {B : Type*} [CommRing B] (e : A ≃+* B)
    {Q I : Ideal A} :
    IsWeaklyQIdeal (Q.map e) (I.map e) ↔ IsWeaklyQIdeal Q I := by
  rw [isWeaklyQIdeal_iff, isWeaklyQIdeal_iff, ne_eq,
    Ideal.map_eq_top_of_bijective _ e.bijective, ← ne_eq]
  refine and_congr Iff.rfl ⟨fun h x y hne hmem hx ↦ ?_, fun h x y hne hmem hx ↦ ?_⟩
  · have hne' : e x * e y ≠ 0 := by
      rw [← map_mul]
      exact (map_ne_zero_iff e e.injective).mpr hne
    have hmem' : e x * e y ∈ I.map e := by
      rw [← map_mul]
      exact Ideal.mem_map_of_mem e hmem
    have hx' : e x ∉ Q.map e := by
      rwa [Ideal.apply_mem_of_equiv_iff]
    exact Ideal.apply_mem_of_equiv_iff.mp (h hne' hmem' hx')
  · obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    have hne' : x' * y' ≠ 0 := fun h0 ↦ hne (by rw [← map_mul, h0, map_zero])
    have hmem' : x' * y' ∈ I := by
      rwa [← map_mul, Ideal.apply_mem_of_equiv_iff] at hmem
    have hx' : x' ∉ Q := fun hq ↦ hx (Ideal.apply_mem_of_equiv_iff.mpr hq)
    exact Ideal.apply_mem_of_equiv_iff.mpr (h hne' hmem' hx')

/-- Pulling back ideals along a ring equivalence preserves and reflects the weakly $Q$-ideal
property. -/
@[simp, grind =]
theorem isWeaklyQIdeal_comap_ringEquiv_iff {B : Type*} [CommRing B] (e : A ≃+* B)
    {Q I : Ideal B} :
    IsWeaklyQIdeal (Q.comap e) (I.comap e) ↔ IsWeaklyQIdeal Q I := by
  rw [← Ideal.map_symm, ← Ideal.map_symm, isWeaklyQIdeal_map_ringEquiv_iff]

/-- Pushing forward ideals along a ring equivalence preserves and reflects the $Q$-ideal
property. -/
@[simp, grind =]
theorem isQIdeal_map_ringEquiv_iff {B : Type*} [CommRing B] (e : A ≃+* B)
    {Q I : Ideal A} :
    IsQIdeal (Q.map e) (I.map e) ↔ IsQIdeal Q I := by
  rw [isQIdeal_iff, isQIdeal_iff, ne_eq, Ideal.map_eq_top_of_bijective _ e.bijective, ← ne_eq]
  refine and_congr Iff.rfl ⟨fun h x y hmem hx ↦ ?_, fun h x y hmem hx ↦ ?_⟩
  · have hmem' : e x * e y ∈ I.map e := by
      rw [← map_mul]
      exact Ideal.mem_map_of_mem e hmem
    have hx' : e x ∉ Q.map e := by
      rwa [Ideal.apply_mem_of_equiv_iff]
    exact Ideal.apply_mem_of_equiv_iff.mp (h hmem' hx')
  · obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    have hmem' : x' * y' ∈ I := by
      rwa [← map_mul, Ideal.apply_mem_of_equiv_iff] at hmem
    have hx' : x' ∉ Q := fun hq ↦ hx (Ideal.apply_mem_of_equiv_iff.mpr hq)
    exact Ideal.apply_mem_of_equiv_iff.mpr (h hmem' hx')

/-- Pulling back ideals along a ring equivalence preserves and reflects the $Q$-ideal
property. -/
@[simp, grind =]
theorem isQIdeal_comap_ringEquiv_iff {B : Type*} [CommRing B] (e : A ≃+* B)
    {Q I : Ideal B} :
    IsQIdeal (Q.comap e) (I.comap e) ↔ IsQIdeal Q I := by
  rw [← Ideal.map_symm, ← Ideal.map_symm, isQIdeal_map_ringEquiv_iff]

end IdealPredicates

/-! ### Separating example in `ZMod 30` -/

section ZModExample

/-- In $\mathbb{Z}/30\mathbb{Z}$, the zero ideal $\bot$ is a weakly $\langle 15 \rangle$-ideal. -/
theorem isWeaklyQIdeal_bot_zmod_thirty :
    IsWeaklyQIdeal (Ideal.span {(15 : ZMod 30)}) (⊥ : Ideal (ZMod 30)) := by
  have : Nontrivial (ZMod 30) := ⟨⟨1, 0, by decide⟩⟩
  exact isWeaklyQIdeal_bot

/-- In $\mathbb{Z}/30\mathbb{Z}$, the zero ideal $\bot$ is not a $\langle 15 \rangle$-ideal,
since $6 \cdot 5 = 0 \in \bot$ with $6 \notin \langle 15 \rangle$ and $5 \notin \bot$. -/
theorem not_isQIdeal_bot_zmod_thirty :
    ¬ IsQIdeal (Ideal.span {(15 : ZMod 30)}) (⊥ : Ideal (ZMod 30)) := by
  intro h
  have h65 : (6 : ZMod 30) * 5 ∈ (⊥ : Ideal (ZMod 30)) :=
    (Submodule.mem_bot (ZMod 30)).mpr (by decide)
  have h6 : (6 : ZMod 30) ∉ Ideal.span {(15 : ZMod 30)} := by
    rw [Ideal.mem_span_singleton]
    rintro ⟨k, hk⟩
    have h215 : (2 : ZMod 30) * 15 = 0 := by decide
    have hmul : (2 : ZMod 30) * 6 = 0 := by
      calc
        (2 : ZMod 30) * 6 = 2 * (15 * k) := congrArg (2 * ·) hk
        _ = (2 * 15) * k := (mul_assoc _ _ _).symm
        _ = 0 := by rw [h215, zero_mul]
    exact (by decide : (2 : ZMod 30) * 6 ≠ 0) hmul
  have h5 : (5 : ZMod 30) ∈ (⊥ : Ideal (ZMod 30)) := h.mem_of_mul_mem h65 h6
  exact (by decide : (5 : ZMod 30) ≠ 0) ((Submodule.mem_bot (ZMod 30)).mp h5)

end ZModExample

end Papers.arxiv_2606_08055
