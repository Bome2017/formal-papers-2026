module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Rank

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.SetTheory.Ordinal.Family

/-!
# Ordinal Limit Parts, Equivalence Relations, and Well-Founded Binary Relations

This module formalizes the ordinal limit part $\omega(\alpha)$, basic equivalence-relation
concepts (classes, saturations, homomorphisms, reductions, and isomorphisms), and ordinal ranks of
well-founded binary relations in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2605_24379.omegaPart`: the limit part $\omega(\alpha) = \omega \cdot (\alpha /
  \omega)$ of an ordinal $\alpha$, together with its supremum formula and Euclidean decomposition
  $\alpha = \omega(\alpha) + m$ ($m \in \mathbb{N}$).
- `Papers.arxiv_2605_24379.equivClass`, `Papers.arxiv_2605_24379.equivSaturation`,
  `Papers.arxiv_2605_24379.IsEquivHom`, `Papers.arxiv_2605_24379.IsEquivReduction`,
  `Papers.arxiv_2605_24379.IsEquivIso`: equivalence classes, saturations, homomorphisms,
  reductions, and isomorphisms of equivalence relations.
- `Papers.arxiv_2605_24379.relNodeRank`, `Papers.arxiv_2605_24379.relRank`,
  `Papers.arxiv_2605_24379.IsRelHom`: ordinal node and relation ranks for well-founded binary
  relations and rank monotonicity along relation homomorphisms.

## Source correspondence

- `manuV1.tex`, Section 2 (lines 229–273): ordinal limit part
  $\omega(\alpha)$, equivalence classes, saturations, homomorphisms, reductions, and isomorphisms.
- `manuV1.tex`, Section 6 (lines 1317–1324): ordinal ranks
  $\rho_R(x)$ and $\rho(R)$ of well-founded binary relations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_24379

open Cardinal Function Order Ordinal Set

/-! ### 1. Ordinal Limit Part (`omegaPart`) -/

section OmegaPart

universe u v

/-- The limit part $\omega(\alpha) = \omega \cdot (\alpha / \omega)$ of an ordinal $\alpha$, equal
to the largest limit ordinal (or $0$) less than or equal to $\alpha$. -/
noncomputable def omegaPart (α : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.omega0 * (α / Ordinal.omega0)

/-- Definitional unfolding of `omegaPart`. -/
theorem omegaPart_def (α : Ordinal.{u}) :
    omegaPart α = Ordinal.omega0 * (α / Ordinal.omega0) :=
  rfl

/-- `omegaPart 0 = 0`. -/
@[simp, grind =]
theorem omegaPart_zero : omegaPart (0 : Ordinal.{u}) = 0 := by
  simp [omegaPart]

/-- The limit part of any ordinal does not exceed the ordinal itself: $\omega(\alpha) \le \alpha$.
-/
theorem omegaPart_le (α : Ordinal.{u}) : omegaPart α ≤ α :=
  Ordinal.mul_div_le α Ordinal.omega0

/-- `omegaPart` is monotone with respect to the ordinal order. -/
theorem omegaPart_mono : Monotone omegaPart.{u} :=
  fun _ _ h ↦ mul_le_mul_right (Ordinal.div_le_left h Ordinal.omega0) Ordinal.omega0

/-- Euclidean division identity $\omega(\alpha) + (\alpha \bmod \omega) = \alpha$. -/
@[simp, grind =]
theorem omegaPart_add_mod (α : Ordinal.{u}) :
    omegaPart α + α % Ordinal.omega0 = α :=
  Ordinal.div_add_mod α Ordinal.omega0

/-- Every ordinal decomposes as $\alpha = \omega(\alpha) + m$ for some natural number $m$. -/
theorem exists_nat_add_omegaPart (α : Ordinal.{u}) :
    ∃ m : ℕ, α = omegaPart α + m := by
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt α Ordinal.omega0_ne_zero)
  exact ⟨m, by rw [← hm, omegaPart_add_mod]⟩

/-- `omegaPart` vanishes if and only if the ordinal is finite ($\alpha < \omega$). -/
@[simp, grind =]
theorem omegaPart_eq_zero_iff {α : Ordinal.{u}} :
    omegaPart α = 0 ↔ α < Ordinal.omega0 := by
  rw [omegaPart_def, mul_eq_zero, or_iff_right Ordinal.omega0_ne_zero,
    ← le_zero_iff, Ordinal.div_le Ordinal.omega0_ne_zero, Order.succ_eq_add_one, zero_add, mul_one]

/-- For every natural number $n$, $\omega(n) = 0$. -/
@[simp, grind =]
theorem omegaPart_natCast (n : ℕ) : omegaPart (n : Ordinal.{u}) = 0 :=
  omegaPart_eq_zero_iff.mpr (Ordinal.natCast_lt_omega0 n)

/-- Adding a natural number on the right leaves `omegaPart` unchanged:
$\omega(\alpha + n) = \omega(\alpha)$. -/
@[simp, grind =]
theorem omegaPart_add_natCast (α : Ordinal.{u}) (n : ℕ) :
    omegaPart (α + n) = omegaPart α := by
  conv_lhs => rw [← omegaPart_add_mod α]
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt α Ordinal.omega0_ne_zero)
  rw [hm, add_assoc, ← Nat.cast_add, omegaPart_def, omegaPart_def,
    Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 (m + n)), add_zero]

/-- Adding $1$ on the right leaves `omegaPart` unchanged: $\omega(\alpha + 1) = \omega(\alpha)$. -/
@[simp, grind =]
theorem omegaPart_add_one (α : Ordinal.{u}) :
    omegaPart (α + 1) = omegaPart α := by
  simpa using omegaPart_add_natCast α 1

/-- Successor version of `omegaPart_add_one`: $\omega(\mathrm{succ}(\alpha)) = \omega(\alpha)$. -/
@[grind =]
theorem omegaPart_succ (α : Ordinal.{u}) :
    omegaPart (Order.succ α) = omegaPart α := by
  rw [Order.succ_eq_add_one, omegaPart_add_one]

/-- `omegaPart` is always a prelimit ordinal (either $0$ or a limit ordinal). -/
theorem isSuccPrelimit_omegaPart (α : Ordinal.{u}) :
    Order.IsSuccPrelimit (omegaPart α) :=
  Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0

/-- Whenever $\omega \le \alpha$, $\omega(\alpha)$ is a successor-limit ordinal. -/
theorem isSuccLimit_omegaPart {α : Ordinal.{u}} (h : Ordinal.omega0 ≤ α) :
    Order.IsSuccLimit (omegaPart α) := by
  refine Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 ?_
  rwa [Ordinal.div_pos Ordinal.omega0_ne_zero]

/-- `omegaPart` is idempotent: $\omega(\omega(\alpha)) = \omega(\alpha)$. -/
@[simp, grind =]
theorem omegaPart_omegaPart (α : Ordinal.{u}) :
    omegaPart (omegaPart α) = omegaPart α := by
  rw [omegaPart_def, omegaPart_def, Ordinal.mul_div_cancel _ Ordinal.omega0_ne_zero]

/-- Characterization of upper bounds of the form $\omega \cdot \beta$ on `omegaPart`:
$\omega(\alpha) \le \omega \cdot \beta \iff \alpha < \omega \cdot \mathrm{succ}(\beta)$. -/
theorem omegaPart_le_omega_mul_iff {α β : Ordinal.{u}} :
    omegaPart α ≤ Ordinal.omega0 * β ↔ α < Ordinal.omega0 * Order.succ β := by
  rw [omegaPart_def, mul_le_mul_iff_right₀ Ordinal.omega0_pos,
    Ordinal.div_le Ordinal.omega0_ne_zero]

/-- An ordinal equals its own limit part if and only if it is a prelimit ordinal. -/
theorem eq_omegaPart_iff_isSuccPrelimit {α : Ordinal.{u}} :
    α = omegaPart α ↔ Order.IsSuccPrelimit α := by
  refine ⟨fun h ↦ h ▸ isSuccPrelimit_omegaPart α, fun h ↦ ?_⟩
  obtain ⟨β, rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp h
  rw [omegaPart_def, Ordinal.mul_div_cancel β Ordinal.omega0_ne_zero]

/-- An ordinal is a limit ordinal if and only if it is positive and equal to its own `omegaPart`.
-/
theorem isSuccLimit_iff_pos_and_eq_omegaPart {α : Ordinal.{u}} :
    Order.IsSuccLimit α ↔ 0 < α ∧ α = omegaPart α := by
  rw [Ordinal.isSuccLimit_iff, pos_iff_ne_zero, eq_omegaPart_iff_isSuccPrelimit]

/-- Supremum formula $\omega(\alpha) = \sup(\{0\} \cup \{\lambda \le \alpha \mid \lambda \text{ is a
limit ordinal}\})$. -/
theorem omegaPart_eq_sSup (α : Ordinal.{u}) :
    omegaPart α =
      sSup ({0} ∪ {l : Ordinal.{u} | l ≤ α ∧ Order.IsSuccLimit l}) := by
  have hbdd : BddAbove ({0} ∪ {l : Ordinal.{u} | l ≤ α ∧ Order.IsSuccLimit l}) := by
    refine ⟨α, ?_⟩
    rintro x (rfl | ⟨hx, -⟩)
    · exact bot_le
    · exact hx
  apply le_antisymm
  · rcases lt_or_ge α Ordinal.omega0 with hlt | hge
    · rw [omegaPart_eq_zero_iff.mpr hlt]
      exact bot_le
    · exact le_csSup hbdd (Or.inr ⟨omegaPart_le α, isSuccLimit_omegaPart hge⟩)
  · refine csSup_le (Set.union_nonempty.mpr (Or.inl (Set.singleton_nonempty 0))) ?_
    rintro x (rfl | ⟨hx, hlim⟩)
    · exact bot_le
    · rw [(isSuccLimit_iff_pos_and_eq_omegaPart.mp hlim).2]
      exact omegaPart_mono hx

/-- `omegaPart` commutes with `Ordinal.lift` across universes. -/
@[simp, grind =]
theorem lift_omegaPart (α : Ordinal.{u}) :
    Ordinal.lift.{v} (omegaPart α) = omegaPart (Ordinal.lift.{v} α) := by
  apply le_antisymm
  · have hdiv : Ordinal.lift.{v} (α / Ordinal.omega0) ≤
        Ordinal.lift.{v} α / Ordinal.omega0 := by
      rw [← Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero, ← Ordinal.lift_omega0.{v, u},
        ← Ordinal.lift_mul, Ordinal.lift_le]
      exact Ordinal.mul_div_le α Ordinal.omega0
    rw [omegaPart_def, Ordinal.lift_mul, Ordinal.lift_omega0, omegaPart_def]
    exact mul_le_mul_right hdiv Ordinal.omega0
  · rw [omegaPart_def α, Ordinal.lift_mul, Ordinal.lift_omega0, omegaPart_le_omega_mul_iff]
    have hlt : α < Ordinal.omega0 * Order.succ (α / Ordinal.omega0) :=
      Ordinal.lt_mul_succ_div α Ordinal.omega0_ne_zero
    have hlt' : Ordinal.lift.{v} α <
        Ordinal.lift.{v} (Ordinal.omega0 * Order.succ (α / Ordinal.omega0)) :=
      Ordinal.lift_lt.mpr hlt
    rwa [Ordinal.lift_mul, Ordinal.lift_omega0, Order.succ_eq_add_one, Ordinal.lift_add,
      Ordinal.lift_one, ← Order.succ_eq_add_one] at hlt'

end OmegaPart

/-! ### 2. Equivalence Relation Classes, Saturations, Homomorphisms & Reductions -/

section EquivalenceRelations

universe u v w

/-- The $E$-equivalence class $[x]_E = \{y \in X \mid x \mathrel{E} y\}$ of an element $x \in X$. -/
def equivClass {X : Type u} (E : Setoid X) (x : X) : Set X :=
  {y : X | E x y}

/-- The $E$-saturation $[A]_E = \{y \in X \mid \exists z \in A,\, y \mathrel{E} z\}$ of a subset
$A \subseteq X$. -/
def equivSaturation {X : Type u} (E : Setoid X) (A : Set X) : Set X :=
  {y : X | ∃ z ∈ A, E y z}

/-- A function $f : X \to Y$ is a homomorphism from $E$ to $F$ if $x \mathrel{E} y$ implies
$f(x) \mathrel{F} f(y)$ for all $x, y \in X$. -/
def IsEquivHom {X : Type u} {Y : Type v} (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, E x y → F (f x) (f y)

/-- A function $f : X \to Y$ is a reduction from $E$ to $F$ if
$x \mathrel{E} y \iff f(x) \mathrel{F} f(y)$ for all $x, y \in X$. -/
def IsEquivReduction {X : Type u} {Y : Type v} (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, E x y ↔ F (f x) (f y)

/-- Two equivalence relations $E$ and $F$ are isomorphic if there exists a bijective reduction from
$E$ to $F$. -/
def IsEquivIso {X : Type u} {Y : Type v} (E : Setoid X) (F : Setoid Y) : Prop :=
  ∃ f : X → Y, Function.Bijective f ∧ IsEquivReduction E F f

/-- Definitional unfolding of `equivClass`. -/
theorem equivClass_def {X : Type u} (E : Setoid X) (x : X) :
    equivClass E x = {y : X | E x y} :=
  rfl

/-- Membership characterization for `equivClass`. -/
@[simp, grind =]
theorem mem_equivClass_iff {X : Type u} {E : Setoid X} {x y : X} :
    y ∈ equivClass E x ↔ E x y :=
  Iff.rfl

/-- Every element belongs to its own equivalence class. -/
theorem self_mem_equivClass {X : Type u} (E : Setoid X) (x : X) :
    x ∈ equivClass E x :=
  E.refl x

/-- Every equivalence class is nonempty. -/
theorem equivClass_nonempty {X : Type u} (E : Setoid X) (x : X) :
    (equivClass E x).Nonempty :=
  ⟨x, self_mem_equivClass E x⟩

/-- Two equivalence classes coincide if and only if their representatives are related. -/
@[simp, grind =]
theorem equivClass_eq_iff {X : Type u} {E : Setoid X} {x y : X} :
    equivClass E x = equivClass E y ↔ E x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hy : y ∈ equivClass E x := h ▸ self_mem_equivClass E y
    exact hy
  · ext z
    exact ⟨fun hxz ↦ E.trans (E.symm h) hxz, fun hyz ↦ E.trans h hyz⟩

/-- Coarser equivalence relations have larger equivalence classes. -/
theorem equivClass_mono {X : Type u} {E₁ E₂ : Setoid X} (h : E₁ ≤ E₂) (x : X) :
    equivClass E₁ x ⊆ equivClass E₂ x :=
  fun _ hy ↦ h hy

/-- Definitional unfolding of `equivSaturation`. -/
theorem equivSaturation_def {X : Type u} (E : Setoid X) (A : Set X) :
    equivSaturation E A = {y : X | ∃ z ∈ A, E y z} :=
  rfl

/-- Membership characterization for `equivSaturation`. -/
@[simp, grind =]
theorem mem_equivSaturation_iff {X : Type u} {E : Setoid X} {A : Set X} {y : X} :
    y ∈ equivSaturation E A ↔ ∃ z ∈ A, E y z :=
  Iff.rfl

/-- Any set is contained in its $E$-saturation. -/
theorem subset_equivSaturation {X : Type u} (E : Setoid X) (A : Set X) :
    A ⊆ equivSaturation E A :=
  fun x hx ↦ ⟨x, hx, E.refl x⟩

/-- The saturation of a singleton $\{x\}$ is the equivalence class $[x]_E$. -/
@[simp, grind =]
theorem equivSaturation_singleton {X : Type u} (E : Setoid X) (x : X) :
    equivSaturation E {x} = equivClass E x := by
  ext y
  simp only [mem_equivSaturation_iff, mem_singleton_iff, exists_eq_left, mem_equivClass_iff]
  exact ⟨E.symm, E.symm⟩

/-- Unfolding characterization for `IsEquivHom`. -/
@[simp, grind =]
theorem isEquivHom_iff {X : Type u} {Y : Type v} {E : Setoid X} {F : Setoid Y} {f : X → Y} :
    IsEquivHom E F f ↔ ∀ ⦃x y : X⦄, E x y → F (f x) (f y) :=
  Iff.rfl

/-- Unfolding characterization for `IsEquivReduction`. -/
@[simp, grind =]
theorem isEquivReduction_iff {X : Type u} {Y : Type v} {E : Setoid X} {F : Setoid Y} {f : X → Y} :
    IsEquivReduction E F f ↔ ∀ ⦃x y : X⦄, E x y ↔ F (f x) (f y) :=
  Iff.rfl

/-- Unfolding characterization for `IsEquivIso`. -/
theorem isEquivIso_iff {X : Type u} {Y : Type v} {E : Setoid X} {F : Setoid Y} :
    IsEquivIso E F ↔ ∃ f : X → Y, Function.Bijective f ∧ IsEquivReduction E F f :=
  Iff.rfl

/-- Every reduction between equivalence relations is a homomorphism. -/
theorem IsEquivReduction.isEquivHom {X : Type u} {Y : Type v} {E : Setoid X} {F : Setoid Y}
    {f : X → Y} (hf : IsEquivReduction E F f) : IsEquivHom E F f :=
  fun _ _ h ↦ hf.mp h

/-- Composition of equivalence relation homomorphisms is a homomorphism. -/
theorem IsEquivHom.comp {X : Type u} {Y : Type v} {Z : Type w} {E : Setoid X} {F : Setoid Y}
    {G : Setoid Z} {g : Y → Z} {f : X → Y} (hg : IsEquivHom F G g) (hf : IsEquivHom E F f) :
    IsEquivHom E G (g ∘ f) :=
  fun _ _ h ↦ hg (hf h)

/-- Composition of equivalence relation reductions is a reduction. -/
theorem IsEquivReduction.comp {X : Type u} {Y : Type v} {Z : Type w} {E : Setoid X}
    {F : Setoid Y} {G : Setoid Z} {g : Y → Z} {f : X → Y}
    (hg : IsEquivReduction F G g) (hf : IsEquivReduction E F f) :
    IsEquivReduction E G (g ∘ f) :=
  fun _ _ ↦ (hf (x := _) (y := _)).trans (hg (x := _) (y := _))

end EquivalenceRelations

/-! ### 3. Well-Founded Binary Relations & Relation Homomorphisms -/

section WellFoundedRelations

universe u v w

/-- The ordinal rank $\rho_R(x)$ of an element $x \in A$ with respect to a binary relation $R$ on
$A$, equal to `Acc.rank` when $x$ is accessible under $R$ and $0$ otherwise. -/
noncomputable def relNodeRank {A : Type u} (R : A → A → Prop) (x : A) : Ordinal.{u} := by
  classical exact if h : Acc R x then h.rank else 0

/-- The ordinal rank $\rho(R) = \sup\{\rho_R(x) + 1 \mid x \in A\}$ of a binary relation $R$ on $A$
when $R$ is well-founded, and $0$ otherwise. -/
noncomputable def relRank {A : Type u} (R : A → A → Prop) : Ordinal.{u} := by
  classical exact if WellFounded R then ⨆ x : A, Order.succ (relNodeRank R x) else 0

/-- A function $f : A \to B$ is a homomorphism of binary relations from $(A, R)$ to $(B, S)$ if
$R(x_1, x_2)$ implies $S(f(x_1), f(x_2))$ for all $x_1, x_2 \in A$. -/
def IsRelHom {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop :=
  ∀ ⦃x₁ x₂ : A⦄, R x₁ x₂ → S (f x₁) (f x₂)

/-- On an accessible element, `relNodeRank` agrees with `Acc.rank`. -/
theorem relNodeRank_of_acc {A : Type u} {R : A → A → Prop} {x : A} (h : Acc R x) :
    relNodeRank R x = h.rank := by
  classical
  change (if hx : Acc R x then hx.rank else 0) = h.rank
  split_ifs
  rfl

/-- Under `WellFounded R`, `relNodeRank R x` satisfies the recursive supremum identity
$\rho_R(x) = \bigsqcup_{R(y, x)} \mathrm{succ}(\rho_R(y))$. -/
theorem relNodeRank_eq {A : Type u} {R : A → A → Prop} (hR : WellFounded R) (x : A) :
    relNodeRank R x = ⨆ y : {y : A // R y x}, Order.succ (relNodeRank R y.1) := by
  rw [relNodeRank_of_acc (hR.apply x), (hR.apply x).rank_eq]
  refine iSup_congr fun y ↦ ?_
  rw [relNodeRank_of_acc ((hR.apply x).inv y.2)]

/-- Under `WellFounded R`, $R(y, x)$ implies $\rho_R(y) < \rho_R(x)$. -/
theorem relNodeRank_lt_of_rel {A : Type u} {R : A → A → Prop} (hR : WellFounded R)
    {x y : A} (h : R y x) : relNodeRank R y < relNodeRank R x := by
  rw [relNodeRank_of_acc (hR.apply y), relNodeRank_of_acc (hR.apply x)]
  exact (hR.apply x).rank_lt_of_rel h

/-- Under `WellFounded R`, an element $x \in A$ has node rank $0$ if and only if it is $R$-minimal
($\forall y,\, \neg R(y, x)$). -/
@[simp, grind =]
theorem relNodeRank_eq_zero_iff_minimal {A : Type u} {R : A → A → Prop} (hR : WellFounded R)
    {x : A} : relNodeRank R x = 0 ↔ ∀ y : A, ¬ R y x := by
  rw [relNodeRank_eq hR x, Ordinal.iSup_eq_zero_iff]
  refine ⟨fun h y hy ↦ (Order.succ_ne_bot _) (h ⟨y, hy⟩), fun h ⟨y, hy⟩ ↦ (h y hy).elim⟩

/-- Under `WellFounded R`, `relRank R` unfolds to $\bigsqcup_{x \in A} \mathrm{succ}(\rho_R(x))$. -/
theorem relRank_eq {A : Type u} {R : A → A → Prop} (hR : WellFounded R) :
    relRank R = ⨆ x : A, Order.succ (relNodeRank R x) := by
  classical
  change (if WellFounded R then ⨆ x : A, Order.succ (relNodeRank R x) else 0) = _
  split_ifs
  rfl

/-- If $R$ is not well-founded, `relRank R = 0` by convention. -/
theorem relRank_of_not_wellFounded {A : Type u} {R : A → A → Prop} (hR : ¬ WellFounded R) :
    relRank R = 0 := by
  classical
  change (if WellFounded R then ⨆ x : A, Order.succ (relNodeRank R x) else 0) = 0
  split_ifs
  rfl

/-- Under `WellFounded R`, every element rank is strictly bounded by the relation rank:
$\rho_R(x) < \rho(R)$. -/
theorem relNodeRank_lt_relRank {A : Type u} {R : A → A → Prop} (hR : WellFounded R) (x : A) :
    relNodeRank R x < relRank R := by
  rw [relRank_eq hR]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun z : A ↦ Order.succ (relNodeRank R z)) x)

/-- Under `WellFounded R`, $\rho(R) = 0$ if and only if $A$ is empty. -/
@[simp, grind =]
theorem relRank_eq_zero_iff {A : Type u} {R : A → A → Prop} (hR : WellFounded R) :
    relRank R = 0 ↔ IsEmpty A := by
  rw [relRank_eq hR, Ordinal.iSup_eq_zero_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ Order.succ_ne_bot _ (h x)⟩, fun h x ↦ h.elim x⟩

/-- Unfolding characterization for `IsRelHom`. -/
@[simp, grind =]
theorem isRelHom_iff {A : Type u} {B : Type v} {R : A → A → Prop} {S : B → B → Prop} {f : A → B} :
    IsRelHom R S f ↔ ∀ ⦃x₁ x₂ : A⦄, R x₁ x₂ → S (f x₁) (f x₂) :=
  Iff.rfl

/-- Composition of relation homomorphisms is a relation homomorphism. -/
theorem IsRelHom.comp {A : Type u} {B : Type v} {C : Type w} {R : A → A → Prop}
    {S : B → B → Prop} {T : C → C → Prop} {g : B → C} {f : A → B}
    (hg : IsRelHom S T g) (hf : IsRelHom R S f) : IsRelHom R T (g ∘ f) :=
  fun _ _ h ↦ hg (hf h)

/-- Pulling back a well-founded relation along a relation homomorphism yields a well-founded
relation. -/
theorem IsRelHom.wellFounded {A : Type u} {B : Type v} {R : A → A → Prop} {S : B → B → Prop}
    {f : A → B} (hf : IsRelHom R S f) (hS : WellFounded S) : WellFounded R :=
  Subrelation.wf (r := InvImage S f) (fun h ↦ hf h) (InvImage.wf f hS)

/-- Universe-polymorphic node-rank monotonicity along a relation homomorphism into a well-founded
relation: $\mathrm{lift}(\rho_R(x)) \le \mathrm{lift}(\rho_S(f(x)))$. -/
theorem IsRelHom.lift_relNodeRank_le {A : Type u} {B : Type v} {R : A → A → Prop}
    {S : B → B → Prop} {f : A → B} (hf : IsRelHom R S f) (hS : WellFounded S) (x : A) :
    Ordinal.lift.{v} (relNodeRank R x) ≤ Ordinal.lift.{u} (relNodeRank S (f x)) := by
  have hR : WellFounded R := hf.wellFounded hS
  induction x using hR.induction with
  | h x ih =>
    rw [relNodeRank_eq hR x, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun y ↦ ?_
    rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one]
    have hlt : relNodeRank S (f y.1) < relNodeRank S (f x) :=
      relNodeRank_lt_of_rel hS (hf y.2)
    have hlt_lift : Ordinal.lift.{u} (relNodeRank S (f y.1)) <
        Ordinal.lift.{u} (relNodeRank S (f x)) :=
      Ordinal.lift_lt.mpr hlt
    exact Order.add_one_le_of_lt ((ih y.1 y.2).trans_lt hlt_lift)

/-- Universe-polymorphic relation-rank monotonicity along a relation homomorphism into a
well-founded relation: $\mathrm{lift}(\rho(R)) \le \mathrm{lift}(\rho(S))$. -/
theorem IsRelHom.lift_relRank_le {A : Type u} {B : Type v} {R : A → A → Prop}
    {S : B → B → Prop} {f : A → B} (hf : IsRelHom R S f) (hS : WellFounded S) :
    Ordinal.lift.{v} (relRank R) ≤ Ordinal.lift.{u} (relRank S) := by
  have hR : WellFounded R := hf.wellFounded hS
  rw [relRank_eq hR, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun x ↦ ?_
  rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one]
  have hlt : Ordinal.lift.{u} (relNodeRank S (f x)) < Ordinal.lift.{u} (relRank S) :=
    Ordinal.lift_lt.mpr (relNodeRank_lt_relRank hS (f x))
  exact Order.add_one_le_of_lt ((hf.lift_relNodeRank_le hS x).trans_lt hlt)

/-- Node-rank monotonicity along a same-universe relation homomorphism into a well-founded relation:
$\rho_R(x) \le \rho_S(f(x))$. -/
theorem IsRelHom.relNodeRank_le {A B : Type u} {R : A → A → Prop} {S : B → B → Prop}
    {f : A → B} (hf : IsRelHom R S f) (hS : WellFounded S) (x : A) :
    relNodeRank R x ≤ relNodeRank S (f x) := by
  simpa only [Ordinal.lift_id] using hf.lift_relNodeRank_le hS x

/-- Relation-rank monotonicity along a same-universe relation homomorphism into a well-founded
relation: $\rho(R) \le \rho(S)$. -/
theorem IsRelHom.relRank_le {A B : Type u} {R : A → A → Prop} {S : B → B → Prop}
    {f : A → B} (hf : IsRelHom R S f) (hS : WellFounded S) :
    relRank R ≤ relRank S := by
  simpa only [Ordinal.lift_id] using hf.lift_relRank_le hS

end WellFoundedRelations

end Papers.arxiv_2605_24379
