module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
   "A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition
   Permutations", arXiv:2609.13968, https://arxiv.org/abs/2609.13968v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
"A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition Permutations",
arXiv:2609.13968 (v1), https://arxiv.org/abs/2609.13968v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2609_13968/README.md.
-/

public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2609_13968.Preliminaries
public import Papers.arxiv_2609_13968.SetPartitionPermutations
public import Papers.arxiv_2609_13968.SquareZeroAlgebra
public import Papers.arxiv_2609_13968.TranslationDesigns

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symplectic Isomorphism, Design Equivalence, and Resolution of the Polujan--Pott Conjecture

Formalizes the trivial extension $I_t \oplus I_t^*$, its elementary abelian $2$-group circle
structure $(I_t \oplus I_t^*, \circ)$, the canonical quadratic form $q(r, \alpha) = \alpha(r)$ and
its nondegenerate symplectic polar form $B$, the nonlinear coordinate group isomorphism
$\Phi_t : (\mathbb{F}_2^{2N}, +) \to (I_t \oplus I_t^*, \circ)$ pulling $q$ back to $f_t$, the
resulting design isomorphism $\mathrm{Dev}(D_{f_t}) \cong S^+(2(2^t - 1))$, the main theorem on the
infinite counterexample family $f_t$, and the disproof of the necessity direction of the
Polujan--Pott conjecture from `arXiv:2609.13968v1`:

1. **Dual space $I_t^*$, dual basis $\{e_S^*\}$, trivial extension $I_t \oplus I_t^*$, and circle
   group $(I_t \oplus I_t^*, \circ)$**: dual module `SquareZeroDual t`, dual basis elements
   `idealDualBasisElem S` with Kronecker delta property $e_S^*(e_T) = \delta_{S, T}$, coordinate
   bijection `coordToDual` ($\beta(z) = \sum_S z_S e_S^*$), direct sum `TrivialExt t`, module action
   `idealActDual` ($(r \cdot \beta)(x) = \beta(r x)$), trivial-extension multiplication
   `trivialExtMul` satisfying $a^2 = 0$, circle operation $a \circ b = a + b + a b$, and the
   elementary abelian $2$-group `CircleGroup t` of order $2^{2(2^t - 1)}$.
2. **Canonical quadratic form $q$, symplectic form $B$, coordinate isomorphism $\Phi_t$, and
   pullback $q \circ \Phi_t = f_t$**: `canonicalQuadForm`, `canonicalPolarBilinForm`,
   `trivialExtSymplecticIsoStd`, `isSymplecticForm_canonicalPolarBilinForm`,
   `isNondegenerateQuadForm_canonicalQuadForm`, nonlinear coordinate map
   $\Phi_t(x, z) = (r(x), \beta(z) + r(x)\beta(z))$ (`coordTransform`), group isomorphism
   `coordTransformAddEquiv`, and pullback identity `canonicalQuadForm_coordTransform`.
3. **Symplectic design isomorphism, main theorem, and disproof of necessity in the Polujan--Pott
   conjecture**: circle-addition invariance $q(a \circ b) = q(a + b)$
   (`canonicalQuadForm_circleOp_eq_add`), translation design isomorphisms
   `setPartitionTranslationDesignIsoCanonical` and `setPartitionTranslationDesignIsoStd`,
   $2$-transitivity of $\mathrm{Aut}(\mathrm{Dev}(D_{f_t}))$, `main_theorem_setPartitionBent`,
   and the disproof of `PolujanPottNecessity` and `PolujanPottConjecture`.

## Main declarations

- `Papers.arxiv_2609_13968.SquareZeroDual`, `Papers.arxiv_2609_13968.idealDualBasisElem`,
  `Papers.arxiv_2609_13968.idealDualBasisElem_apply_idealBasisElem`,
  `Papers.arxiv_2609_13968.coordToDual`, `Papers.arxiv_2609_13968.squareZeroDualEquivFun`,
  `Papers.arxiv_2609_13968.TrivialExt`, `Papers.arxiv_2609_13968.idealActDual`,
  `Papers.arxiv_2609_13968.trivialExtMul`, `Papers.arxiv_2609_13968.trivialExtMul_self_eq_zero`,
  `Papers.arxiv_2609_13968.circleOp`, `Papers.arxiv_2609_13968.CircleGroup`,
  `Papers.arxiv_2609_13968.card_circleGroup`, `Papers.arxiv_2609_13968.circleGroup_add_self`:
  dual space $I_t^*$, trivial extension $I_t \oplus I_t^*$, and elementary abelian $2$-group
  $(I_t \oplus I_t^*, \circ)$.
- `Papers.arxiv_2609_13968.canonicalQuadForm`,
  `Papers.arxiv_2609_13968.canonicalPolarBilinForm`,
  `Papers.arxiv_2609_13968.trivialExtLinearEquivProd`,
  `Papers.arxiv_2609_13968.trivialExtSymplecticIsoStd`,
  `Papers.arxiv_2609_13968.isSymplecticForm_canonicalPolarBilinForm`,
  `Papers.arxiv_2609_13968.isNondegenerateQuadForm_canonicalQuadForm`,
  `Papers.arxiv_2609_13968.coordTransform`, `Papers.arxiv_2609_13968.coordTransform_add`,
  `Papers.arxiv_2609_13968.coordTransform_bijective`,
  `Papers.arxiv_2609_13968.coordTransformAddEquiv`,
  `Papers.arxiv_2609_13968.canonicalQuadForm_coordTransform`:
  canonical quadratic and symplectic forms on $I_t \oplus I_t^*$, group isomorphism $\Phi_t$, and
  pullback $q(\Phi_t(x, z)) = f_t(x, z)$.
- `Papers.arxiv_2609_13968.canonicalQuadForm_circleOp_eq_add`,
  `Papers.arxiv_2609_13968.setPartitionBentFun_add_eq_canonicalQuadForm`,
  `Papers.arxiv_2609_13968.setPartitionTranslationDesignIsoCanonical`,
  `Papers.arxiv_2609_13968.setPartitionTranslationDesignIsoStd`,
  `Papers.arxiv_2609_13968.isTwoTransitiveAction_setPartitionBentFun`,
  `Papers.arxiv_2609_13968.isTwoTransitiveAction_prodToSum_setPartitionBentFun`,
  `Papers.arxiv_2609_13968.main_theorem_setPartitionBent`,
  `Papers.arxiv_2609_13968.not_exists_isEAEquivalent_canonicalMM_setPartitionBentFun`,
  `Papers.arxiv_2609_13968.exists_counterexample_polujanPottNecessity_of_three_le`,
  `Papers.arxiv_2609_13968.not_polujanPottNecessity`,
  `Papers.arxiv_2609_13968.not_polujanPottConjecture`:
  translation design isomorphism to $S^+(2(2^t - 1))$, 2-transitivity, main theorem, and disproof of
  the Polujan--Pott conjecture.

## Source correspondence

Sections I-A, I-B, IV-C, and IV-D of `proof_.tex`
(`arXiv:2609.13968v1`):

- Section IV-C (lines 564--593, equations (8)--(10), Proposition IV.5):
  `SquareZeroDual`, `idealDualBasisElem`, `idealDualBasisElem_apply_idealBasisElem`, `TrivialExt`,
  `idealActDual`, `trivialExtMul`, `trivialExtMul_self_eq_zero`, `circleOp`, `CircleGroup`,
  `card_circleGroup`, `circleGroup_add_self`.
- Section IV-C (lines 596--726, equations (11)--(15), Definition IV.6,
  Theorems `\label{thm:isomorphism}` and `\label{thm:pullback}`):
  `canonicalQuadForm`, `canonicalPolarBilinForm`, `isSymplecticForm_canonicalPolarBilinForm`,
  `isNondegenerateQuadForm_canonicalQuadForm`, `coordToDual`, `coordTransform`,
  `coordTransform_add`, `coordTransform_bijective`, `coordTransformAddEquiv`,
  `canonicalQuadForm_coordTransform`.
- Section IV-D(3) and Section I-B (lines 174--187, 729--777, Theorem `\label{thm:main-intro}`,
  Conjecture `\label{p1}`):
  `canonicalQuadForm_circleOp_eq_add`, `setPartitionTranslationDesignIsoCanonical`,
  `setPartitionTranslationDesignIsoStd`, `isTwoTransitiveAction_setPartitionBentFun`,
  `main_theorem_setPartitionBent`, `not_exists_isEAEquivalent_canonicalMM_setPartitionBentFun`,
  `not_polujanPottNecessity`, `not_polujanPottConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13968

open BooleanFunction BlockIncidence

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma elem2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [zmod2_add_self]
    _ = 0 := zero_smul _ _

/-! ### 1. Dual Space $I_t^*$, Trivial Extension $I_t \oplus I_t^*$, and Circle Group -/

section DualAndCircleGroup

variable {t : ℕ}

/-- The dual $\mathbb{F}_2$-vector space $I_t^* = \mathrm{Hom}_{\mathbb{F}_2}(I_t, \mathbb{F}_2)$.
-/
abbrev SquareZeroDual (t : ℕ) : Type := Module.Dual (ZMod 2) (SquareZeroIdeal t)

/-- The dual basis element $e_S^* \in I_t^*$ corresponding to $e_S \in I_t$ for
$S \in \mathrm{NonemptySubsets}\,t$. -/
noncomputable def idealDualBasisElem (S : NonemptySubsets t) : SquareZeroDual t :=
  (squareZeroIdealBasis t).coord S

/-- Definitional unfolding of `idealDualBasisElem`. -/
theorem idealDualBasisElem_def (S : NonemptySubsets t) :
    idealDualBasisElem S = (squareZeroIdealBasis t).coord S :=
  rfl

/-- Evaluating $e_S^*$ on $r \in I_t$ extracts the $S$-coordinate of $r$ in the basis $\{e_T\}$. -/
@[simp, grind =]
theorem idealDualBasisElem_apply (S : NonemptySubsets t) (r : SquareZeroIdeal t) :
    idealDualBasisElem S r = squareZeroIdealEquivFun t r S := by
  rw [idealDualBasisElem_def, Module.Basis.coord_apply, squareZeroIdealBasis_repr_apply]

/-- Kronecker delta property of the dual basis: $e_S^*(e_T) = \delta_{S, T}$. -/
@[grind =]
theorem idealDualBasisElem_apply_idealBasisElem (S T : NonemptySubsets t) :
    idealDualBasisElem S (idealBasisElem T) = if S = T then 1 else 0 := by
  rw [idealDualBasisElem_apply, squareZeroIdealEquivFun_idealBasisElem, Pi.single_apply]

/-- The linear coordinate map $\beta : \mathbb{F}_2^N \to I_t^*$ defined by
$\beta(z) = \sum_{\emptyset \neq S \subseteq [t]} z_S e_S^*$. -/
noncomputable def coordToDual (z : NonemptySubsets t → ZMod 2) : SquareZeroDual t :=
  ∑ S : NonemptySubsets t, z S • idealDualBasisElem S

/-- Definitional unfolding of `coordToDual`. -/
theorem coordToDual_def (z : NonemptySubsets t → ZMod 2) :
    coordToDual z = ∑ S : NonemptySubsets t, z S • idealDualBasisElem S :=
  rfl

/-- Evaluating $\beta(z)$ on $r \in I_t$ computes the dot product of $z$ with the coordinate vector
of $r$. -/
@[simp, grind =]
theorem coordToDual_apply (z : NonemptySubsets t → ZMod 2) (r : SquareZeroIdeal t) :
    coordToDual z r = dotProduct z (squareZeroIdealEquivFun t r) := by
  simp [coordToDual_def, LinearMap.sum_apply, dotProduct]

/-- Evaluating $\beta(z)$ on a basis element $e_S$ yields $z_S$. -/
@[grind =]
theorem coordToDual_apply_idealBasisElem (z : NonemptySubsets t → ZMod 2)
    (S : NonemptySubsets t) :
    coordToDual z (idealBasisElem S) = z S := by
  rw [coordToDual_apply, squareZeroIdealEquivFun_idealBasisElem, dotProduct_single, mul_one]

/-- `coordToDual` preserves addition: $\beta(z + w) = \beta(z) + \beta(w)$. -/
@[simp]
theorem coordToDual_add (z w : NonemptySubsets t → ZMod 2) :
    coordToDual (z + w) = coordToDual z + coordToDual w := by
  ext r
  simp [add_dotProduct]

/-- `coordToDual` preserves scalar multiplication. -/
@[simp]
theorem coordToDual_smul (c : ZMod 2) (z : NonemptySubsets t → ZMod 2) :
    coordToDual (c • z) = c • coordToDual z := by
  ext r
  simp [smul_dotProduct]

/-- `coordToDual` maps `0` to `0`. -/
@[simp]
theorem coordToDual_zero : coordToDual (0 : NonemptySubsets t → ZMod 2) = 0 := by
  ext r
  simp

/-- Explicit $\mathbb{F}_2$-linear equivalence between $I_t^*$ and
$\mathrm{NonemptySubsets}\,t \to \mathbb{F}_2$ sending $\alpha \mapsto (S \mapsto \alpha(e_S))$ with
inverse `coordToDual`. -/
noncomputable def squareZeroDualEquivFun (t : ℕ) :
    SquareZeroDual t ≃ₗ[ZMod 2] (NonemptySubsets t → ZMod 2) where
  toFun α S := α (idealBasisElem S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := coordToDual
  left_inv α := by
    ext r
    have hr : r = ∑ S : NonemptySubsets t, squareZeroIdealEquivFun t r S • idealBasisElem S :=
      ((squareZeroIdealEquivFun t).symm_apply_apply r).symm
    conv_rhs => rw [hr, map_sum]
    simp only [coordToDual_apply, dotProduct, map_smul, smul_eq_mul, mul_comm]
  right_inv z := by
    ext S
    exact coordToDual_apply_idealBasisElem z S

/-- Definitional unfolding of `squareZeroDualEquivFun`. -/
theorem squareZeroDualEquivFun_def (t : ℕ) :
    squareZeroDualEquivFun t =
      { toFun := fun α S ↦ α (idealBasisElem S)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := coordToDual
        left_inv := (squareZeroDualEquivFun t).left_inv
        right_inv := (squareZeroDualEquivFun t).right_inv } :=
  rfl

/-- Forward evaluation of `squareZeroDualEquivFun`. -/
@[simp, grind =]
theorem squareZeroDualEquivFun_apply (α : SquareZeroDual t) (S : NonemptySubsets t) :
    squareZeroDualEquivFun t α S = α (idealBasisElem S) :=
  rfl

/-- Inverse evaluation of `squareZeroDualEquivFun` is `coordToDual`. -/
@[simp, grind =]
theorem squareZeroDualEquivFun_symm_apply (z : NonemptySubsets t → ZMod 2) :
    (squareZeroDualEquivFun t).symm z = coordToDual z :=
  rfl

/-- Applying `squareZeroDualEquivFun t` to `coordToDual z` recovers `z`. -/
@[simp, grind =]
theorem squareZeroDualEquivFun_coordToDual (z : NonemptySubsets t → ZMod 2) :
    squareZeroDualEquivFun t (coordToDual z) = z :=
  (squareZeroDualEquivFun t).apply_symm_apply z

/-- Evaluating any functional $\alpha \in I_t^*$ on $r \in I_t$ equals the dot product of their
coordinate representations. -/
theorem dual_apply_eq_dotProduct (r : SquareZeroIdeal t) (α : SquareZeroDual t) :
    α r = dotProduct (squareZeroIdealEquivFun t r) (squareZeroDualEquivFun t α) := by
  have hα : α = coordToDual (squareZeroDualEquivFun t α) :=
    ((squareZeroDualEquivFun t).symm_apply_apply α).symm
  conv_lhs => rw [hα]
  rw [coordToDual_apply, dotProduct_comm]

/-- Finiteness of $I_t^*$ via `squareZeroDualEquivFun`. -/
noncomputable instance instFintypeSquareZeroDual (t : ℕ) : Fintype (SquareZeroDual t) :=
  Fintype.ofEquiv (NonemptySubsets t → ZMod 2) (squareZeroDualEquivFun t).toEquiv.symm

/-- The cardinality of $I_t^*$ is $2^{2^t - 1}$. -/
theorem card_squareZeroDual (t : ℕ) :
    Fintype.card (SquareZeroDual t) = 2 ^ (2 ^ t - 1) := by
  rw [Fintype.card_congr (squareZeroDualEquivFun t).toEquiv, Fintype.card_fun, ZMod.card,
    card_nonemptySubsets]

/-- The direct sum $\mathbb{F}_2$-vector space $I_t \oplus I_t^*$. -/
abbrev TrivialExt (t : ℕ) : Type := SquareZeroIdeal t × SquareZeroDual t

/-- The cardinality of $I_t \oplus I_t^*$ is $2^{2(2^t - 1)}$. -/
theorem card_trivialExt (t : ℕ) :
    Fintype.card (TrivialExt t) = 2 ^ (2 * (2 ^ t - 1)) := by
  rw [Fintype.card_prod, card_squareZeroIdeal, card_squareZeroDual, ← pow_add, two_mul]

/-- The $\mathbb{F}_2$-dimension of $I_t \oplus I_t^*$ is $2(2^t - 1)$. -/
theorem finrank_trivialExt (t : ℕ) :
    Module.finrank (ZMod 2) (TrivialExt t) = 2 * (2 ^ t - 1) := by
  have hdual : Module.finrank (ZMod 2) (SquareZeroDual t) = 2 ^ t - 1 := by
    rw [LinearEquiv.finrank_eq (squareZeroDualEquivFun t), Module.finrank_pi, card_nonemptySubsets]
  rw [Module.finrank_prod, finrank_squareZeroIdeal, hdual, two_mul]

/-- Action of $r \in I_t$ on $\beta \in I_t^*$ defined by $(r \cdot \beta)(x) = \beta(r x)$. -/
noncomputable def idealActDual (r : SquareZeroIdeal t) (β : SquareZeroDual t) : SquareZeroDual t
    where
  toFun x := β (r * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' c x := by rw [mul_smul_comm, map_smul]; rfl

/-- Definitional unfolding of `idealActDual`. -/
theorem idealActDual_def (r : SquareZeroIdeal t) (β : SquareZeroDual t) :
    idealActDual r β =
      { toFun := fun x ↦ β (r * x)
        map_add' := fun x y ↦ by rw [mul_add, map_add]
        map_smul' := fun c x ↦ by rw [mul_smul_comm, map_smul]; rfl } :=
  rfl

/-- Pointwise evaluation of `idealActDual`: $(r \cdot \beta)(x) = \beta(r x)$. -/
@[simp, grind =]
theorem idealActDual_apply (r : SquareZeroIdeal t) (β : SquareZeroDual t)
    (x : SquareZeroIdeal t) :
    idealActDual r β x = β (r * x) :=
  rfl

/-- Additivity of `idealActDual` in the ideal argument:
$(r + s)\beta = r\beta + s\beta$. -/
@[simp]
theorem idealActDual_add_left (r s : SquareZeroIdeal t) (β : SquareZeroDual t) :
    idealActDual (r + s) β = idealActDual r β + idealActDual s β := by
  ext x
  simp [add_mul]

/-- Additivity of `idealActDual` in the dual argument:
$r(\beta + \gamma) = r\beta + r\gamma$. -/
@[simp]
theorem idealActDual_add_right (r : SquareZeroIdeal t) (β γ : SquareZeroDual t) :
    idealActDual r (β + γ) = idealActDual r β + idealActDual r γ := by
  ext x
  simp

/-- Zero ideal element acts as zero on $I_t^*$. -/
@[simp]
theorem idealActDual_zero_left (β : SquareZeroDual t) :
    idealActDual (0 : SquareZeroIdeal t) β = 0 := by
  ext x
  simp

/-- Any ideal element acting on $0 \in I_t^*$ gives $0$. -/
@[simp]
theorem idealActDual_zero_right (r : SquareZeroIdeal t) :
    idealActDual r (0 : SquareZeroDual t) = 0 := by
  ext x
  simp

/-- Associativity of `idealActDual` with multiplication in $I_t$:
$(r s) \cdot \beta = r \cdot (s \cdot \beta)$. -/
theorem idealActDual_mul (r s : SquareZeroIdeal t) (β : SquareZeroDual t) :
    idealActDual (r * s) β = idealActDual r (idealActDual s β) := by
  ext x
  simp [mul_comm r s, mul_assoc]

/-- Commutativity of two ideal actions on $I_t^*$:
$r \cdot (s \cdot \beta) = s \cdot (r \cdot \beta)$. -/
theorem idealActDual_comm (r s : SquareZeroIdeal t) (β : SquareZeroDual t) :
    idealActDual r (idealActDual s β) = idealActDual s (idealActDual r β) := by
  rw [← idealActDual_mul, ← idealActDual_mul, mul_comm]

/-- Acting twice by the same $r \in I_t$ annihilates any $\beta \in I_t^*$:
$r \cdot (r \cdot \beta) = 0$. -/
@[simp]
theorem idealActDual_self (r : SquareZeroIdeal t) (β : SquareZeroDual t) :
    idealActDual r (idealActDual r β) = 0 := by
  rw [← idealActDual_mul, ideal_mul_self_eq_zero, idealActDual_zero_left]

/-- Evaluating $r \cdot \beta$ at $r$ itself vanishes since $r^2 = 0$: $(r \cdot \beta)(r) = 0$. -/
theorem idealActDual_apply_self (r : SquareZeroIdeal t) (β : SquareZeroDual t) :
    idealActDual r β r = 0 := by
  rw [idealActDual_apply, ideal_mul_self_eq_zero, map_zero]

/-- For every $r \in I_t$, the linear endomorphism $\beta \mapsto \beta + r \cdot \beta$ on $I_t^*$
is an involution: $(1 + r)^2 \beta = \beta$. -/
theorem idealActDual_add_involutive (r : SquareZeroIdeal t) :
    Function.Involutive (fun β : SquareZeroDual t ↦ β + idealActDual r β) := fun β ↦ by
  dsimp only
  rw [idealActDual_add_right, idealActDual_self, add_zero, add_assoc, elem2_add_self, add_zero]

/-- Multiplication on the trivial extension $I_t \oplus I_t^*$:
$(r, \alpha)(s, \beta) = (r s, r \beta + s \alpha)$. -/
noncomputable def trivialExtMul (a b : TrivialExt t) : TrivialExt t :=
  (a.1 * b.1, idealActDual a.1 b.2 + idealActDual b.1 a.2)

/-- Definitional unfolding of `trivialExtMul`. -/
theorem trivialExtMul_def (a b : TrivialExt t) :
    trivialExtMul a b = (a.1 * b.1, idealActDual a.1 b.2 + idealActDual b.1 a.2) :=
  rfl

/-- First projection of `trivialExtMul`. -/
@[simp, grind =]
theorem trivialExtMul_fst (a b : TrivialExt t) :
    (trivialExtMul a b).1 = a.1 * b.1 :=
  rfl

/-- Second projection of `trivialExtMul`. -/
@[simp, grind =]
theorem trivialExtMul_snd (a b : TrivialExt t) :
    (trivialExtMul a b).2 = idealActDual a.1 b.2 + idealActDual b.1 a.2 :=
  rfl

/-- Commutativity of `trivialExtMul`. -/
theorem trivialExtMul_comm (a b : TrivialExt t) :
    trivialExtMul a b = trivialExtMul b a := by
  ext1
  · exact mul_comm a.1 b.1
  · exact add_comm _ _

/-- Associativity of `trivialExtMul`. -/
theorem trivialExtMul_assoc (a b c : TrivialExt t) :
    trivialExtMul (trivialExtMul a b) c = trivialExtMul a (trivialExtMul b c) := by
  ext1
  · exact mul_assoc a.1 b.1 c.1
  · simp only [trivialExtMul_snd, trivialExtMul_fst, idealActDual_add_right, idealActDual_mul]
    rw [idealActDual_comm c.1 a.1, idealActDual_comm c.1 b.1]
    abel

/-- Left distributivity of `trivialExtMul` over addition. -/
theorem trivialExtMul_add (a b c : TrivialExt t) :
    trivialExtMul a (b + c) = trivialExtMul a b + trivialExtMul a c := by
  ext1
  · exact mul_add a.1 b.1 c.1
  · simp only [trivialExtMul_snd, Prod.fst_add, Prod.snd_add, idealActDual_add_right,
      idealActDual_add_left]
    abel

/-- Right distributivity of `trivialExtMul` over addition. -/
theorem add_trivialExtMul (a b c : TrivialExt t) :
    trivialExtMul (a + b) c = trivialExtMul a c + trivialExtMul b c := by
  rw [trivialExtMul_comm, trivialExtMul_add, trivialExtMul_comm c a, trivialExtMul_comm c b]

/-- Right multiplication by `0` in `TrivialExt t`. -/
@[simp]
theorem trivialExtMul_zero (a : TrivialExt t) :
    trivialExtMul a 0 = 0 := by
  ext1 <;> simp

/-- Left multiplication by `0` in `TrivialExt t`. -/
@[simp]
theorem zero_trivialExtMul (a : TrivialExt t) :
    trivialExtMul 0 a = 0 := by
  ext1 <;> simp

/-- Every element $a \in I_t \oplus I_t^*$ satisfies $a^2 = 0$. -/
@[simp]
theorem trivialExtMul_self_eq_zero (a : TrivialExt t) :
    trivialExtMul a a = 0 := by
  ext1
  · exact ideal_mul_self_eq_zero a.1
  · exact elem2_add_self (idealActDual a.1 a.2)

/-- The circle operation $a \circ b = a + b + a b$ on $I_t \oplus I_t^*$. -/
noncomputable def circleOp (a b : TrivialExt t) : TrivialExt t :=
  a + b + trivialExtMul a b

/-- Definitional unfolding of `circleOp`. -/
theorem circleOp_def (a b : TrivialExt t) :
    circleOp a b = a + b + trivialExtMul a b :=
  rfl

/-- First component of `circleOp a b`: $r + s + r s$. -/
@[simp, grind =]
theorem circleOp_fst (a b : TrivialExt t) :
    (circleOp a b).1 = a.1 + b.1 + a.1 * b.1 :=
  rfl

/-- Second component of `circleOp a b`: $\alpha + \beta + r \beta + s \alpha$. -/
@[simp, grind =]
theorem circleOp_snd (a b : TrivialExt t) :
    (circleOp a b).2 = a.2 + b.2 + (idealActDual a.1 b.2 + idealActDual b.1 a.2) :=
  rfl

/-- Commutativity of `circleOp`. -/
theorem circleOp_comm (a b : TrivialExt t) :
    circleOp a b = circleOp b a := by
  rw [circleOp_def, circleOp_def, add_comm a b, trivialExtMul_comm]

/-- Associativity of `circleOp`. -/
theorem circleOp_assoc (a b c : TrivialExt t) :
    circleOp (circleOp a b) c = circleOp a (circleOp b c) := by
  simp only [circleOp_def, add_trivialExtMul, trivialExtMul_add, trivialExtMul_assoc]
  abel

/-- Right identity `0` for `circleOp`. -/
@[simp]
theorem circleOp_zero (a : TrivialExt t) :
    circleOp a 0 = a := by
  simp [circleOp_def]

/-- Left identity `0` for `circleOp`. -/
@[simp]
theorem zero_circleOp (a : TrivialExt t) :
    circleOp 0 a = a := by
  simp [circleOp_def]

/-- Every element of $I_t \oplus I_t^*$ has order dividing $2$ under `circleOp`:
$a \circ a = 0$. -/
@[simp]
theorem circleOp_self (a : TrivialExt t) :
    circleOp a a = 0 := by
  rw [circleOp_def, elem2_add_self, trivialExtMul_self_eq_zero, add_zero]

/-- Type wrapper equipping $I_t \oplus I_t^*$ with the elementary abelian $2$-group structure given
by `circleOp`. -/
@[ext]
structure CircleGroup (t : ℕ) where
  /-- The underlying pair in $I_t \oplus I_t^*$. -/
  toTrivialExt : TrivialExt t

/-- Equivalence between `TrivialExt t` and `CircleGroup t`. -/
def CircleGroup.ofTrivialExt (t : ℕ) : TrivialExt t ≃ CircleGroup t where
  toFun a := ⟨a⟩
  invFun a := a.toTrivialExt
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instZeroCircleGroup (t : ℕ) : Zero (CircleGroup t) := ⟨⟨0⟩⟩
noncomputable instance instAddCircleGroup (t : ℕ) : Add (CircleGroup t) :=
  ⟨fun a b ↦ ⟨circleOp a.toTrivialExt b.toTrivialExt⟩⟩
instance instNegCircleGroup (t : ℕ) : Neg (CircleGroup t) := ⟨id⟩
noncomputable instance instSubCircleGroup (t : ℕ) : Sub (CircleGroup t) :=
  ⟨fun a b ↦ ⟨circleOp a.toTrivialExt b.toTrivialExt⟩⟩

@[simp, grind =]
theorem CircleGroup.toTrivialExt_zero : (0 : CircleGroup t).toTrivialExt = 0 := rfl

@[simp, grind =]
theorem CircleGroup.toTrivialExt_add (a b : CircleGroup t) :
    (a + b).toTrivialExt = circleOp a.toTrivialExt b.toTrivialExt := rfl

@[simp, grind =]
theorem CircleGroup.toTrivialExt_neg (a : CircleGroup t) :
    (-a).toTrivialExt = a.toTrivialExt := rfl

noncomputable instance instAddCommGroupCircleGroup (t : ℕ) : AddCommGroup (CircleGroup t) where
  add_assoc a b c := CircleGroup.ext (circleOp_assoc a.1 b.1 c.1)
  zero_add a := CircleGroup.ext (zero_circleOp a.1)
  add_zero a := CircleGroup.ext (circleOp_zero a.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := CircleGroup.ext (circleOp_self a.1)
  add_comm a b := CircleGroup.ext (circleOp_comm a.1 b.1)
  sub_eq_add_neg _ _ := rfl

noncomputable instance instFintypeCircleGroup (t : ℕ) : Fintype (CircleGroup t) :=
  Fintype.ofEquiv (TrivialExt t) (CircleGroup.ofTrivialExt t)

/-- $(I_t \oplus I_t^*, \circ)$ has order $2^{2(2^t - 1)}$. -/
theorem card_circleGroup (t : ℕ) :
    Fintype.card (CircleGroup t) = 2 ^ (2 * (2 ^ t - 1)) := by
  rw [Fintype.card_congr (CircleGroup.ofTrivialExt t).symm, card_trivialExt]

/-- Every element of `CircleGroup t` satisfies $a + a = 0$ ($a \circ a = 0$). -/
@[simp]
theorem circleGroup_add_self (a : CircleGroup t) : a + a = 0 :=
  CircleGroup.ext (circleOp_self a.toTrivialExt)

end DualAndCircleGroup

/-! ### 2. Canonical Quadratic Form $q$, Symplectic Form $B$, Isomorphism $\Phi_t$, and Pullback -/

section SymplecticIsomorphismAndPullback

variable {t : ℕ}

/-- The canonical quadratic form $q : I_t \oplus I_t^* \to \mathbb{F}_2$ defined by
$q(r, \alpha) = \alpha(r)$. -/
def canonicalQuadForm (a : TrivialExt t) : ZMod 2 :=
  a.2 a.1

/-- Definitional unfolding of `canonicalQuadForm`. -/
theorem canonicalQuadForm_def (a : TrivialExt t) :
    canonicalQuadForm a = a.2 a.1 :=
  rfl

/-- Pointwise evaluation of `canonicalQuadForm`. -/
@[simp, grind =]
theorem canonicalQuadForm_apply (r : SquareZeroIdeal t) (α : SquareZeroDual t) :
    canonicalQuadForm (r, α) = α r :=
  rfl

/-- `canonicalQuadForm` vanishes at `0`. -/
@[simp]
theorem canonicalQuadForm_zero : canonicalQuadForm (0 : TrivialExt t) = 0 :=
  rfl

/-- The canonical symplectic polar bilinear form $B : (I_t \oplus I_t^*)^2 \to \mathbb{F}_2$
defined by $B((r, \alpha), (s, \beta)) = \alpha(s) + \beta(r)$. -/
noncomputable def canonicalPolarBilinForm (t : ℕ) :
    LinearMap.BilinForm (ZMod 2) (TrivialExt t) :=
  LinearMap.mk₂ (ZMod 2) (fun a b ↦ a.2 b.1 + b.2 a.1)
    (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
    (fun c a b ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)
    (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
    (fun c a b ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)

/-- Definitional unfolding of `canonicalPolarBilinForm`. -/
theorem canonicalPolarBilinForm_def (t : ℕ) :
    canonicalPolarBilinForm t =
      LinearMap.mk₂ (ZMod 2) (fun a b ↦ a.2 b.1 + b.2 a.1)
        (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
        (fun c a b ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
          ring)
        (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
        (fun c a b ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
          ring) :=
  rfl

/-- Pointwise evaluation of `canonicalPolarBilinForm`. -/
@[simp, grind =]
theorem canonicalPolarBilinForm_apply (a b : TrivialExt t) :
    canonicalPolarBilinForm t a b = a.2 b.1 + b.2 a.1 :=
  rfl

/-- Quadratic expansion $q(a + b) = q(a) + q(b) + B(a, b)$ on $I_t \oplus I_t^*$. -/
theorem canonicalQuadForm_add (a b : TrivialExt t) :
    canonicalQuadForm (a + b) =
      canonicalQuadForm a + canonicalQuadForm b + canonicalPolarBilinForm t a b := by
  simp only [canonicalQuadForm_def, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add,
    canonicalPolarBilinForm_apply]
  ring

/-- The polar form $q(a + b) + q(a) + q(b)$ of `canonicalQuadForm` equals
`canonicalPolarBilinForm t`. -/
theorem polarForm_canonicalQuadForm_eq (a b : TrivialExt t) :
    polarForm canonicalQuadForm a b = canonicalPolarBilinForm t a b :=
  polarForm_eq_of_isNondegenerateQuadForm canonicalQuadForm_add a b

/-- Coordinate linear equivalence
$I_t \oplus I_t^* \simeq_{\mathbb{F}_2} \mathbb{F}_2^N \times \mathbb{F}_2^N$ induced by the dual
bases $\{e_S\}$ and $\{e_S^*\}$. -/
noncomputable def trivialExtLinearEquivProd (t : ℕ) :
    TrivialExt t ≃ₗ[ZMod 2] ((NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :=
  (squareZeroIdealEquivFun t).prodCongr (squareZeroDualEquivFun t)

/-- Definitional unfolding of `trivialExtLinearEquivProd`. -/
theorem trivialExtLinearEquivProd_def (t : ℕ) :
    trivialExtLinearEquivProd t =
      (squareZeroIdealEquivFun t).prodCongr (squareZeroDualEquivFun t) :=
  rfl

/-- Forward evaluation of `trivialExtLinearEquivProd`. -/
@[simp, grind =]
theorem trivialExtLinearEquivProd_apply (a : TrivialExt t) :
    trivialExtLinearEquivProd t a =
      (squareZeroIdealEquivFun t a.1, squareZeroDualEquivFun t a.2) :=
  rfl

/-- Inverse evaluation of `trivialExtLinearEquivProd`. -/
@[simp, grind =]
theorem trivialExtLinearEquivProd_symm_apply
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    (trivialExtLinearEquivProd t).symm p =
      ((squareZeroIdealEquivFun t).symm p.1, coordToDual p.2) :=
  rfl

/-- `trivialExtLinearEquivProd t` intertwines `canonicalQuadForm` with `stdQuadForm`. -/
theorem stdQuadForm_trivialExtLinearEquivProd (a : TrivialExt t) :
    stdQuadForm (trivialExtLinearEquivProd t a) = canonicalQuadForm a :=
  (dual_apply_eq_dotProduct a.1 a.2).symm

/-- `trivialExtLinearEquivProd t).symm` intertwines `stdQuadForm` with `canonicalQuadForm`. -/
theorem canonicalQuadForm_trivialExtLinearEquivProd_symm
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    canonicalQuadForm ((trivialExtLinearEquivProd t).symm p) = stdQuadForm p := by
  rw [← stdQuadForm_trivialExtLinearEquivProd, LinearEquiv.apply_symm_apply]

/-- `trivialExtLinearEquivProd t` intertwines `canonicalPolarBilinForm t` with
`stdSymplecticForm`. -/
theorem stdSymplecticForm_trivialExtLinearEquivProd (a b : TrivialExt t) :
    stdSymplecticForm (trivialExtLinearEquivProd t a) (trivialExtLinearEquivProd t b) =
      canonicalPolarBilinForm t a b := by
  simp only [trivialExtLinearEquivProd_apply, stdSymplecticForm_apply,
    canonicalPolarBilinForm_apply, dual_apply_eq_dotProduct a.1 b.2,
    dual_apply_eq_dotProduct b.1 a.2, dotProduct_comm (squareZeroIdealEquivFun t b.1)]
  ring

/-- Symplectic isomorphism between $(I_t \oplus I_t^*, B)$ and the standard hyperbolic symplectic
space $(\mathbb{F}_2^N \times \mathbb{F}_2^N, \omega_{\mathrm{std}})$. -/
noncomputable def trivialExtSymplecticIsoStd (t : ℕ) :
    SymplecticIso (canonicalPolarBilinForm t) (stdSymplecticForm (ι := NonemptySubsets t)) :=
  SymplecticIso.mkOfEquiv (trivialExtLinearEquivProd t)
    stdSymplecticForm_trivialExtLinearEquivProd

/-- The polar bilinear form $B$ on $I_t \oplus I_t^*$ is an alternating, nondegenerate symplectic
bilinear form. -/
theorem isSymplecticForm_canonicalPolarBilinForm (t : ℕ) :
    IsSymplecticForm (canonicalPolarBilinForm t) :=
  (trivialExtSymplecticIsoStd t).isSymplecticForm_iff.mpr isSymplecticForm_stdSymplecticForm

/-- The canonical quadratic form $q(r, \alpha) = \alpha(r)$ on $I_t \oplus I_t^*$ is a
nondegenerate quadratic form. -/
theorem isNondegenerateQuadForm_canonicalQuadForm (t : ℕ) :
    IsNondegenerateQuadForm (canonicalQuadForm (t := t)) :=
  ⟨canonicalQuadForm_zero, canonicalPolarBilinForm t,
    (isSymplecticForm_canonicalPolarBilinForm t).1,
    (isSymplecticForm_canonicalPolarBilinForm t).2,
    canonicalQuadForm_add⟩

/-- The nonlinear coordinate transformation $\Phi_t : \mathbb{F}_2^N \times \mathbb{F}_2^N \to
I_t \oplus I_t^*$ defined by $\Phi_t(x, z) = (r(x), \beta(z) + r(x) \beta(z))$. -/
noncomputable def coordTransform (t : ℕ)
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) : TrivialExt t :=
  (coordToIdeal p.1, coordToDual p.2 + idealActDual (coordToIdeal p.1) (coordToDual p.2))

/-- Definitional unfolding of `coordTransform`. -/
theorem coordTransform_def (t : ℕ)
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    coordTransform t p =
      (coordToIdeal p.1, coordToDual p.2 + idealActDual (coordToIdeal p.1) (coordToDual p.2)) :=
  rfl

/-- First component of $\Phi_t(x, z)$ is $r(x)$. -/
@[simp, grind =]
theorem coordTransform_fst (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    (coordTransform t p).1 = coordToIdeal p.1 :=
  rfl

/-- Second component of $\Phi_t(x, z)$ is $\beta(z) + r(x) \beta(z)$. -/
@[simp, grind =]
theorem coordTransform_snd (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    (coordTransform t p).2 =
      coordToDual p.2 + idealActDual (coordToIdeal p.1) (coordToDual p.2) :=
  rfl

/-- $\Phi_t(0) = 0$. -/
@[simp]
theorem coordTransform_zero :
    coordTransform t (0 : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) = 0 := by
  ext1 <;> simp [coordTransform_def]

/-- $\Phi_t$ is a group homomorphism from $(\mathbb{F}_2^{2N}, +)$ to $(I_t \oplus I_t^*, \circ)$:
$\Phi_t(p + q) = \Phi_t(p) \circ \Phi_t(q)$. -/
theorem coordTransform_add
    (p q : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    coordTransform t (p + q) = circleOp (coordTransform t p) (coordTransform t q) := by
  ext1
  · simp [coordToIdeal_add]
  · simp only [coordTransform_snd, coordTransform_fst, circleOp_snd, Prod.fst_add, Prod.snd_add,
      coordToDual_add, coordToIdeal_add, idealActDual_add_left, idealActDual_add_right,
      ← idealActDual_mul, mul_comm (coordToIdeal q.1) (coordToIdeal p.1)]
    abel

/-- The coordinate transformation $\Phi_t : \mathbb{F}_2^{2N} \to I_t \oplus I_t^*$ is bijective. -/
theorem coordTransform_bijective (t : ℕ) :
    Function.Bijective (coordTransform t) := by
  constructor
  · intro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h
    have hx : x₁ = x₂ := (coordToIdeal_bijective t).1 (congrArg Prod.fst h)
    subst hx
    have hsnd := congrArg Prod.snd h
    dsimp only [coordTransform_snd] at hsnd
    have hβ : coordToDual z₁ = coordToDual z₂ :=
      (idealActDual_add_involutive (coordToIdeal x₁)).injective hsnd
    have hz : z₁ = z₂ := (squareZeroDualEquivFun t).symm.injective hβ
    subst hz
    rfl
  · rintro ⟨r, α⟩
    obtain ⟨x, rfl⟩ := (coordToIdeal_bijective t).2 r
    let β : SquareZeroDual t := α + idealActDual (coordToIdeal x) α
    let z : NonemptySubsets t → ZMod 2 := squareZeroDualEquivFun t β
    refine ⟨(x, z), ?_⟩
    ext1
    · rfl
    · change coordToDual z + idealActDual (coordToIdeal x) (coordToDual z) = α
      have hβ : coordToDual z = β := (squareZeroDualEquivFun t).symm_apply_apply β
      rw [hβ]
      exact idealActDual_add_involutive (coordToIdeal x) α

/-- The explicit group isomorphism
$\Phi_t : (\mathbb{F}_2^{2N}, +) \simeq_+ (I_t \oplus I_t^*, \circ)$. -/
noncomputable def coordTransformAddEquiv (t : ℕ) :
    ((NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) ≃+ CircleGroup t where
  toEquiv :=
    (Equiv.ofBijective (coordTransform t) (coordTransform_bijective t)).trans
      (CircleGroup.ofTrivialExt t)
  map_add' p q := CircleGroup.ext (coordTransform_add p q)

/-- Definitional unfolding of `coordTransformAddEquiv`. -/
theorem coordTransformAddEquiv_def (t : ℕ)
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    (coordTransformAddEquiv t p).toTrivialExt = coordTransform t p :=
  rfl

/-- Pullback theorem: for all $(x, z) \in \mathbb{F}_2^{2N}$, $q(\Phi_t(x, z)) = f_t(x, z)$. -/
@[simp, grind =]
theorem canonicalQuadForm_coordTransform
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    canonicalQuadForm (coordTransform t p) = setPartitionBentFun t p := by
  rcases p with ⟨x, z⟩
  simp only [canonicalQuadForm_def, coordTransform_fst, coordTransform_snd, LinearMap.add_apply,
    idealActDual_apply_self, add_zero, coordToDual_apply, squareZeroIdealEquivFun_coordToIdeal,
    setPartitionBentFun_apply]

end SymplecticIsomorphismAndPullback

/-! ### 3. Symplectic Design Isomorphism, Main Theorem, and Disproof of Polujan--Pott Necessity -/

section DesignIsomorphismAndMainTheorem

variable {t : ℕ}

/-- Crucial characteristic-$2$ square-zero cancellation identity: on $I_t \oplus I_t^*$, the
canonical quadratic form $q$ takes identical values on the circle product $a \circ b$ and the
vector-space sum $a + b$:
$q(a \circ b) = q(a + b)$. -/
theorem canonicalQuadForm_circleOp_eq_add (a b : TrivialExt t) :
    canonicalQuadForm (circleOp a b) = canonicalQuadForm (a + b) := by
  rcases a with ⟨r, α⟩
  rcases b with ⟨s, β⟩
  simp only [canonicalQuadForm_def, circleOp_fst, circleOp_snd, Prod.fst_add, Prod.snd_add,
    LinearMap.add_apply, map_add, idealActDual_apply]
  have hr2 : r * r = 0 := ideal_mul_self_eq_zero r
  have hs2 : s * s = 0 := ideal_mul_self_eq_zero s
  have hr2s : r * (r * s) = 0 := by rw [← mul_assoc, hr2, zero_mul]
  have hs2r : s * (r * s) = 0 := by rw [mul_comm r s, ← mul_assoc, hs2, zero_mul]
  rw [hr2, hs2, hr2s, hs2r, mul_comm s r, map_zero, map_zero]
  refine (?_ : _ =
    (α r + β r + (α s + β s)) + (α (r * s) + α (r * s)) + (β (r * s) + β (r * s))).trans ?_
  · ring
  · rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

/-- Translates of $f_t$ in $(\mathbb{F}_2^{2N}, +)$ pull back additive translates of $q$ in
$(I_t \oplus I_t^*, +)$ under $\Phi_t$:
$f_t(p + q) = q(\Phi_t(p) + \Phi_t(q))$. -/
theorem setPartitionBentFun_add_eq_canonicalQuadForm
    (p q : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    setPartitionBentFun t (p + q) =
      canonicalQuadForm (coordTransform t p + coordTransform t q) := by
  rw [← canonicalQuadForm_coordTransform (p + q), coordTransform_add,
    canonicalQuadForm_circleOp_eq_add]

/-- The coordinate transformation $\Phi_t$ maps the support $D_{f_t}$ bijectively onto $D_q$:
$\Phi_t^{-1}(D_q) = D_{f_t}$. -/
theorem mem_supportSet_coordTransform_iff
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    coordTransform t p ∈ supportSet (canonicalQuadForm (t := t)) ↔
      p ∈ supportSet (setPartitionBentFun t) := by
  simp [canonicalQuadForm_coordTransform]

/-- Explicit incidence isomorphism between the translation design of $f_t$ and the translation
design of the canonical quadratic form $q$ on $I_t \oplus I_t^*$. -/
noncomputable def setPartitionTranslationDesignIsoCanonical (t : ℕ) :
    Iso (translationDesignBlocks (setPartitionBentFun t))
      (translationDesignBlocks (canonicalQuadForm (t := t))) :=
  let e := Equiv.ofBijective (coordTransform t) (coordTransform_bijective t)
  Iso.mkOfEquivs e e fun p q ↦ by
    simp only [e, Equiv.ofBijective_apply, mem_translationDesignBlocks_iff,
      setPartitionBentFun_add_eq_canonicalQuadForm]

/-- Explicit incidence isomorphism between the translation design of $f_t$ on
$(\mathrm{NonemptySubsets}\,t \to \mathbb{F}_2)^2$ and the classical symplectic design $S^+(2N)$
induced by `stdQuadForm`. -/
noncomputable def setPartitionTranslationDesignIsoStd (t : ℕ) :
    Iso (translationDesignBlocks (setPartitionBentFun t))
      (translationDesignBlocks (stdQuadForm (ι := NonemptySubsets t))) :=
  have hfun : (fun a : TrivialExt t ↦
      stdQuadForm (trivialExtLinearEquivProd t a + 0)) = canonicalQuadForm := by
    ext a
    rw [add_zero, stdQuadForm_trivialExtLinearEquivProd]
  (setPartitionTranslationDesignIsoCanonical t).trans
    (hfun ▸ translationDesignIsoOfLinearEquiv (trivialExtLinearEquivProd t) 0 stdQuadForm)

/-- Explicit incidence isomorphism between the translation design of
`prodToSum (NonemptySubsets t) (setPartitionBentFun t)` on
$\mathrm{NonemptySubsets}\,t \oplus \mathrm{NonemptySubsets}\,t \to \mathbb{F}_2$ and the classical
symplectic design $S^+(2N)$. -/
noncomputable def prodToSumSetPartitionTranslationDesignIsoStd (t : ℕ) :
    Iso (translationDesignBlocks (prodToSum (NonemptySubsets t) (setPartitionBentFun t)))
      (translationDesignBlocks (stdQuadForm (ι := NonemptySubsets t))) :=
  have hfun : (fun v : NonemptySubsets t ⊕ NonemptySubsets t → ZMod 2 ↦
      setPartitionBentFun t (sumArrowLinearEquivProdArrow (NonemptySubsets t) v + 0)) =
      prodToSum (NonemptySubsets t) (setPartitionBentFun t) := by
    ext v
    simp
  (hfun ▸ translationDesignIsoOfLinearEquiv
    (sumArrowLinearEquivProdArrow (NonemptySubsets t)) 0 (setPartitionBentFun t)).trans
    (setPartitionTranslationDesignIsoStd t)

private lemma nonempty_nonemptySubsets (ht : 1 ≤ t) : Nonempty (NonemptySubsets t) :=
  ⟨topNonemptySubset ht⟩

/-- For $t \ge 1$, the full automorphism group of the translation design of $f_t$ acts
$2$-transitively on $(\mathrm{NonemptySubsets}\,t \to \mathbb{F}_2)^2$. -/
theorem isTwoTransitiveAction_setPartitionBentFun (ht : 1 ≤ t) :
    IsTwoTransitiveAction (TranslationDesignAut (setPartitionBentFun t))
      ((NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) := by
  have : Nonempty (NonemptySubsets t) := nonempty_nonemptySubsets ht
  have hstd := isTwoTransitiveAction_translationDesignAut_stdQuadForm
    (ι := NonemptySubsets t) 0
  have hfun : (fun p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2) ↦
      stdQuadForm p + 0) = stdQuadForm := by
    ext p
    simp
  rw [hfun] at hstd
  exact (Iso.isTwoTransitiveAction_iff (setPartitionTranslationDesignIsoStd t)).mpr hstd

/-- For $t \ge 1$, the full automorphism group of the translation design of
`prodToSum (NonemptySubsets t) (setPartitionBentFun t)` acts $2$-transitively on
$\mathrm{NonemptySubsets}\,t \oplus \mathrm{NonemptySubsets}\,t \to \mathbb{F}_2$. -/
theorem isTwoTransitiveAction_prodToSum_setPartitionBentFun (ht : 1 ≤ t) :
    IsTwoTransitiveAction
      (TranslationDesignAut (prodToSum (NonemptySubsets t) (setPartitionBentFun t)))
      (NonemptySubsets t ⊕ NonemptySubsets t → ZMod 2) := by
  have : Nonempty (NonemptySubsets t) := nonempty_nonemptySubsets ht
  have hstd := isTwoTransitiveAction_translationDesignAut_stdQuadForm
    (ι := NonemptySubsets t) 0
  have hfun : (fun p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2) ↦
      stdQuadForm p + 0) = stdQuadForm := by
    ext p
    simp
  rw [hfun] at hstd
  exact (Iso.isTwoTransitiveAction_iff (prodToSumSetPartitionTranslationDesignIsoStd t)).mpr hstd

/-- **Main Theorem** on the set-partition Maiorana--McFarland bent family $f_t$ for $t \ge 2$:
1. $f_t$ is a Maiorana--McFarland bent function in $2(2^t - 1)$ variables;
2. The algebraic degree of $f_t$ is $\deg(f_t) = t + 1$;
3. The translation design of $f_t$ is isomorphic to the classical symplectic design
   $S^+(2(2^t - 1))$ and has a $2$-transitive automorphism group. -/
theorem main_theorem_setPartitionBent (ht : 2 ≤ t) :
    (IsMaioranaMcFarland (setPartitionBentFun t) ∧
      IsProdBent (setPartitionBentFun t) ∧
      IsBentAt (2 ^ t - 1) (prodToSum (NonemptySubsets t) (setPartitionBentFun t))) ∧
    algDegree (prodToSum (NonemptySubsets t) (setPartitionBentFun t)) = t + 1 ∧
    Nonempty (Iso (translationDesignBlocks (setPartitionBentFun t))
      (translationDesignBlocks (stdQuadForm (ι := NonemptySubsets t)))) ∧
    IsTwoTransitiveAction (TranslationDesignAut (setPartitionBentFun t))
      ((NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) := by
  have ht1 : 1 ≤ t := by omega
  refine ⟨⟨isMaioranaMcFarland_setPartitionBentFun t,
      isProdBent_setPartitionBentFun t,
      isBentAt_setPartitionBentFun t⟩,
    algDegree_setPartitionBentFun ht1,
    ⟨setPartitionTranslationDesignIsoStd t⟩,
    isTwoTransitiveAction_setPartitionBentFun ht1⟩

/-- For every $t \ge 3$, $f_t$ is not EA-equivalent to any canonical Maiorana--McFarland function
$(x, y) \mapsto x \cdot y + g(y)$ with $\deg(g) \le 3$. -/
theorem not_exists_isEAEquivalent_canonicalMM_setPartitionBentFun (ht : 3 ≤ t) :
    ¬ ∃ g : (NonemptySubsets t → ZMod 2) → ZMod 2,
      algDegree g ≤ 3 ∧
      IsEAEquivalent (prodToSum (NonemptySubsets t) (canonicalMM g))
        (prodToSum (NonemptySubsets t) (setPartitionBentFun t)) := by
  rintro ⟨g, hdeg, hEA⟩
  have hle3 : algDegree (prodToSum (NonemptySubsets t) (setPartitionBentFun t)) ≤ 3 :=
    algDegree_le_three_of_isEAEquivalent_canonicalMM hdeg hEA
  have heq : algDegree (prodToSum (NonemptySubsets t) (setPartitionBentFun t)) = t + 1 :=
    algDegree_setPartitionBentFun (by omega)
  omega

/-! ### 4. Coordinate Reindexing to `Fin (2 ^ t - 1)` and Disproof of Polujan--Pott Necessity -/

section ReindexToFin

variable {σ τ : Type*}

/-- Linear equivalence `(τ → ZMod 2) ≃ₗ[ZMod 2] (σ → ZMod 2)` induced by an index equivalence
`e : σ ≃ τ`. -/
def reindexLinearEquiv (e : σ ≃ τ) : (τ → ZMod 2) ≃ₗ[ZMod 2] (σ → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e

@[simp]
theorem reindexLinearEquiv_apply (e : σ ≃ τ) (x : τ → ZMod 2) (i : σ) :
    reindexLinearEquiv e x i = x (e i) :=
  rfl

@[simp]
theorem reindexLinearEquiv_symm_apply (e : σ ≃ τ) (y : σ → ZMod 2) (j : τ) :
    (reindexLinearEquiv e).symm y j = y (e.symm j) :=
  rfl

variable [Fintype σ] [Fintype τ]

private lemma dotProduct_reindexLinearEquiv (e : σ ≃ τ) (x y : τ → ZMod 2) :
    dotProduct (reindexLinearEquiv e x) (reindexLinearEquiv e y) = dotProduct x y :=
  Equiv.sum_comp e fun j ↦ x j * y j

/-- Reindexing variables along `e : σ ≃ τ` preserves `algDegree`. -/
theorem algDegree_comp_reindexLinearEquiv [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (f : (σ → ZMod 2) → ZMod 2) :
    algDegree (f ∘ reindexLinearEquiv e) = algDegree f := by
  have h1 : algDegree (f ∘ reindexLinearEquiv e) ≤ algDegree f := by
    have hfun : f ∘ reindexLinearEquiv e = fun x ↦ f ((reindexLinearEquiv e).toLinearMap x + 0) :=
      by ext x; simp
    rw [hfun]
    exact algDegree_comp_linear_add_le f (reindexLinearEquiv e).toLinearMap 0
  have h2 : algDegree f ≤ algDegree (f ∘ reindexLinearEquiv e) := by
    have hfun : f = fun y ↦ (f ∘ reindexLinearEquiv e)
        ((reindexLinearEquiv e).symm.toLinearMap y + 0) := by
      ext y; simp
    conv_lhs => rw [hfun]
    exact algDegree_comp_linear_add_le (f ∘ reindexLinearEquiv e)
      (reindexLinearEquiv e).symm.toLinearMap 0
  exact le_antisymm h1 h2

/-- Reindexing variables along `e : σ ≃ τ` preserves `walshHadamard`. -/
theorem walshHadamard_comp_reindexLinearEquiv (e : σ ≃ τ) (f : (σ → ZMod 2) → ZMod 2)
    (ω : τ → ZMod 2) :
    walshHadamard (f ∘ reindexLinearEquiv e) ω =
      walshHadamard f (reindexLinearEquiv e ω) := by
  classical
  rw [walshHadamard_def, walshHadamard_def]
  conv_rhs => rw [← Equiv.sum_comp (reindexLinearEquiv e).toEquiv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change zmod2Sign (f (reindexLinearEquiv e x) + dotProduct ω x) =
    zmod2Sign (f (reindexLinearEquiv e x) +
      dotProduct (reindexLinearEquiv e ω) (reindexLinearEquiv e x))
  rw [dotProduct_reindexLinearEquiv]

/-- Reindexing variables along `e : σ ≃ τ` preserves `IsBentAt`. -/
theorem isBentAt_comp_reindexLinearEquiv (e : σ ≃ τ) {m : ℕ} (f : (σ → ZMod 2) → ZMod 2) :
    IsBentAt m (f ∘ reindexLinearEquiv e) ↔ IsBentAt m f := by
  rw [isBentAt_iff, isBentAt_iff, Fintype.card_congr e]
  refine and_congr_right fun _ ↦ ⟨fun h ω ↦ ?_, fun h ω ↦ ?_⟩
  · have hω := h ((reindexLinearEquiv e).symm ω)
    rwa [walshHadamard_comp_reindexLinearEquiv, LinearEquiv.apply_symm_apply] at hω
  · rw [walshHadamard_comp_reindexLinearEquiv]
    exact h (reindexLinearEquiv e ω)

/-- Reindexing variables along `e : σ ≃ τ` preserves `2`-transitivity of `TranslationDesignAut`. -/
theorem isTwoTransitiveAction_comp_reindexLinearEquiv [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (f : (σ → ZMod 2) → ZMod 2) :
    IsTwoTransitiveAction (TranslationDesignAut (f ∘ reindexLinearEquiv e)) (τ → ZMod 2) ↔
      IsTwoTransitiveAction (TranslationDesignAut f) (σ → ZMod 2) := by
  have hfun : (fun x : τ → ZMod 2 ↦ f (reindexLinearEquiv e x + 0)) = f ∘ reindexLinearEquiv e := by
    ext x; simp
  exact Iso.isTwoTransitiveAction_iff
    (hfun ▸ translationDesignIsoOfLinearEquiv (reindexLinearEquiv e) 0 f)

end ReindexToFin

/-- Reindexed set-partition bent function on `Fin (2 ^ t - 1) ⊕ Fin (2 ^ t - 1) → ZMod 2`. -/
noncomputable def finSetPartitionBentFun (t : ℕ) :
    (Fin (2 ^ t - 1) ⊕ Fin (2 ^ t - 1) → ZMod 2) → ZMod 2 :=
  let e : NonemptySubsets t ≃ Fin (2 ^ t - 1) :=
    Fintype.equivOfCardEq (by rw [card_nonemptySubsets, Fintype.card_fin])
  prodToSum (NonemptySubsets t) (setPartitionBentFun t) ∘
    reindexLinearEquiv (Equiv.sumCongr e e)

/-- `finSetPartitionBentFun t` is bent at $N = 2^t - 1$. -/
theorem isBentAt_finSetPartitionBentFun (t : ℕ) :
    IsBentAt (2 ^ t - 1) (finSetPartitionBentFun t) := by
  dsimp [finSetPartitionBentFun]
  exact (isBentAt_comp_reindexLinearEquiv _ _).mpr (isBentAt_setPartitionBentFun t)

/-- For $t \ge 1$, `finSetPartitionBentFun t` has algebraic degree $t + 1$. -/
theorem algDegree_finSetPartitionBentFun (ht : 1 ≤ t) :
    algDegree (finSetPartitionBentFun t) = t + 1 := by
  dsimp [finSetPartitionBentFun]
  rw [algDegree_comp_reindexLinearEquiv, prodToSum_def, algDegree_setPartitionBentFun ht]

/-- For $t \ge 1$, the translation design of `finSetPartitionBentFun t` has a $2$-transitive
automorphism group. -/
theorem isTwoTransitiveAction_finSetPartitionBentFun (ht : 1 ≤ t) :
    IsTwoTransitiveAction (TranslationDesignAut (finSetPartitionBentFun t))
      (Fin (2 ^ t - 1) ⊕ Fin (2 ^ t - 1) → ZMod 2) := by
  dsimp [finSetPartitionBentFun]
  exact (isTwoTransitiveAction_comp_reindexLinearEquiv _ _).mpr
    (isTwoTransitiveAction_prodToSum_setPartitionBentFun ht)

/-- For every $t \ge 3$, `finSetPartitionBentFun t` is an explicit counterexample in
$2(2^t - 1)$ variables to the necessity direction of the Polujan--Pott conjecture: it is bent with
$2^t - 1 \ge 3$ and has a $2$-transitive translation design automorphism group, yet its algebraic
degree is $t + 1 \ge 4$ so it is not EA-equivalent to any cubic Maiorana--McFarland function
$(x, y) \mapsto x \cdot y + g(y)$ with $\deg(g) \le 3$. -/
theorem exists_counterexample_polujanPottNecessity_of_three_le (ht : 3 ≤ t) :
    3 ≤ 2 ^ t - 1 ∧
    IsBentAt (2 ^ t - 1) (finSetPartitionBentFun t) ∧
    IsTwoTransitiveAction (TranslationDesignAut (finSetPartitionBentFun t))
      (Fin (2 ^ t - 1) ⊕ Fin (2 ^ t - 1) → ZMod 2) ∧
    algDegree (finSetPartitionBentFun t) = t + 1 ∧
    ¬ ∃ g : (Fin (2 ^ t - 1) → ZMod 2) → ZMod 2,
      algDegree g ≤ 3 ∧
      IsEAEquivalent (prodToSum (Fin (2 ^ t - 1)) (canonicalMM g))
        (finSetPartitionBentFun t) := by
  have ht1 : 1 ≤ t := by omega
  have hpow : 8 ≤ 2 ^ t := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  refine ⟨by omega,
    isBentAt_finSetPartitionBentFun t,
    isTwoTransitiveAction_finSetPartitionBentFun ht1,
    algDegree_finSetPartitionBentFun ht1, ?_⟩
  rintro ⟨g, hdeg, hEA⟩
  have hle3 : algDegree (finSetPartitionBentFun t) ≤ 3 :=
    algDegree_le_three_of_isEAEquivalent_canonicalMM hdeg hEA
  have heq : algDegree (finSetPartitionBentFun t) = t + 1 :=
    algDegree_finSetPartitionBentFun ht1
  omega

/-- The necessity direction of the Polujan--Pott conjecture is false. -/
theorem not_polujanPottNecessity : ¬ PolujanPottNecessity := by
  intro hnec
  obtain ⟨hn, hbent, h2t, _, hnotEA⟩ :=
    exists_counterexample_polujanPottNecessity_of_three_le (t := 3) (by decide)
  exact hnotEA (hnec hn (finSetPartitionBentFun 3) hbent h2t)

/-- The full Polujan--Pott equivalence conjecture is false (while sufficiency holds, necessity fails
for all $t \ge 3$). -/
theorem not_polujanPottConjecture : ¬ PolujanPottConjecture := by
  rw [polujanPottConjecture_iff_sufficiency_and_necessity]
  rintro ⟨_, hnec⟩
  exact not_polujanPottNecessity hnec

end DesignIsomorphismAndMainTheorem

end Papers.arxiv_2609_13968
