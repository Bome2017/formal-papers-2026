module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
"A Machine-Checked Proof that Gardam's A2-tilde Lattice Does Not Have Unique Products",
arXiv:2609.22380 (v1), https://arxiv.org/abs/2609.22380. Original paper copyright (c) 2026
Ibrahim Mian, Shayaan Siddique, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2609.22380/README.md.
-/

public import PaperLib.GroupTheory.Presentation.Tietze.Abelianization
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.Abel

/-!
# Presentation and Finite Quotients of Gardam's $\tilde{A}_2$ Lattice

This module formalizes the two-generator, two-relator group presentation
$$\Gamma = \bigl\langle a, b \;\bigm|\;
  a b a^2 b^{-1} a^2 b^{-2},\; a b^3 a b^4 a^{-1} b \bigr\rangle$$
of Gardam's $\tilde{A}_2$ lattice (`arXiv:2609.22380v1`), together with the unique-product
background characterizations and the two finite quotients used to separate words in $\Gamma$:
the abelianization isomorphism $\Gamma^{\mathrm{ab}} \cong \mathbb{Z}/42\mathbb{Z}$ via the
surjection $\psi : \Gamma \to \mathrm{Multiplicative}(\mathrm{ZMod}\ 42)$ ($a \mapsto -8$,
$b \mapsto 1$), and the alternating quotient $\varphi : \Gamma \to \mathrm{Perm}(\mathrm{Fin}\ 4)$
sending $a \mapsto (0\;1\;2)$ and $b \mapsto (1\;3\;2)$ with image $A_4$.

## Main declarations

- `Papers.arxiv_2609_22380.uniqueProds_iff_existsUnique_mul`,
  `Papers.arxiv_2609_22380.uniqueProds_iff_existsUnique_set_mul`,
  `Papers.arxiv_2609_22380.noZeroDivisors_monoidAlgebra_of_uniqueProds`: unique-representation
  characterizations of `UniqueProds` and Passman's absence of zero divisors in group algebras
  `MonoidAlgebra K G` over fields.
- `Papers.arxiv_2609_22380.relator1`, `Papers.arxiv_2609_22380.relator2`,
  `Papers.arxiv_2609_22380.gardamRelators`, `Papers.arxiv_2609_22380.Gamma`,
  `Papers.arxiv_2609_22380.a`, `Papers.arxiv_2609_22380.b`,
  `Papers.arxiv_2609_22380.relator1_eq_one`, `Papers.arxiv_2609_22380.relator2_eq_one`,
  `Papers.arxiv_2609_22380.closure_a_b`: presentation and canonical generators of $\Gamma$.
- `Papers.arxiv_2609_22380.evalWord`, `Papers.arxiv_2609_22380.lift`,
  `Papers.arxiv_2609_22380.hom_ext`: signed-word evaluation on `List (Fin 2 × Bool)` and universal
  property of $\Gamma$.
- `Papers.arxiv_2609_22380.exponentMatrix`, `Papers.arxiv_2609_22380.det_exponentMatrix`,
  `Papers.arxiv_2609_22380.psi`, `Papers.arxiv_2609_22380.psi_surjective`,
  `Papers.arxiv_2609_22380.abelianizationAddEquiv`,
  `Papers.arxiv_2609_22380.abelianizationMulEquiv`,
  `Papers.arxiv_2609_22380.exponentQuotientAddEquiv`,
  `Papers.arxiv_2609_22380.card_abelianization`: relator exponent sums, determinant $42$, the
  surjection $\psi$, and the abelianization isomorphisms $\Gamma^{\mathrm{ab}} \cong
  \mathbb{Z}/42\mathbb{Z}$.
- `Papers.arxiv_2609_22380.permA`, `Papers.arxiv_2609_22380.permB`,
  `Papers.arxiv_2609_22380.isThreeCycle_permA`, `Papers.arxiv_2609_22380.isThreeCycle_permB`,
  `Papers.arxiv_2609_22380.phi`, `Papers.arxiv_2609_22380.closure_permA_permB`,
  `Papers.arxiv_2609_22380.range_phi_eq_alternatingGroup`: the $3$-cycles $(0\;1\;2)$ and
  $(1\;3\;2)$ and the homomorphism $\varphi$ from $\Gamma$ onto `alternatingGroup (Fin 4)`.

## Source correspondence

- `\label{def:up}` and Section 2.1 (`\label{sec:background}`):
  `Papers.arxiv_2609_22380.uniqueProds_iff_existsUnique_mul`,
  `Papers.arxiv_2609_22380.uniqueProds_iff_existsUnique_set_mul`,
  `Papers.arxiv_2609_22380.noZeroDivisors_monoidAlgebra_of_uniqueProds`.
- `\label{eq:presentation}` (`\label{thm:gardam}`, `\label{sec:intro}`):
  `Papers.arxiv_2609_22380.relator1`, `Papers.arxiv_2609_22380.relator2`,
  `Papers.arxiv_2609_22380.gardamRelators`, `Papers.arxiv_2609_22380.Gamma`,
  `Papers.arxiv_2609_22380.a`, `Papers.arxiv_2609_22380.b`,
  `Papers.arxiv_2609_22380.relator1_eq_one`, `Papers.arxiv_2609_22380.relator2_eq_one`,
  `Papers.arxiv_2609_22380.closure_a_b`, `Papers.arxiv_2609_22380.evalWord`,
  `Papers.arxiv_2609_22380.lift`, `Papers.arxiv_2609_22380.hom_ext`.
- `\label{sec:gamma}` and `\label{eq:ab}`:
  `Papers.arxiv_2609_22380.toAdd_exponentSum_relator1_zero`,
  `Papers.arxiv_2609_22380.toAdd_exponentSum_relator1_one`,
  `Papers.arxiv_2609_22380.toAdd_exponentSum_relator2_zero`,
  `Papers.arxiv_2609_22380.toAdd_exponentSum_relator2_one`,
  `Papers.arxiv_2609_22380.exponentMatrix`, `Papers.arxiv_2609_22380.det_exponentMatrix`,
  `Papers.arxiv_2609_22380.psi`, `Papers.arxiv_2609_22380.psi_surjective`,
  `Papers.arxiv_2609_22380.abelianizationAddEquiv`,
  `Papers.arxiv_2609_22380.abelianizationMulEquiv`,
  `Papers.arxiv_2609_22380.exponentQuotientAddEquiv`,
  `Papers.arxiv_2609_22380.card_abelianization`.
- `\label{sec:distcerts}`:
  `Papers.arxiv_2609_22380.permA`, `Papers.arxiv_2609_22380.permB`,
  `Papers.arxiv_2609_22380.isThreeCycle_permA`, `Papers.arxiv_2609_22380.isThreeCycle_permB`,
  `Papers.arxiv_2609_22380.permA_three`, `Papers.arxiv_2609_22380.permB_zero`,
  `Papers.arxiv_2609_22380.permA_mem_alternatingGroup`,
  `Papers.arxiv_2609_22380.permB_mem_alternatingGroup`,
  `Papers.arxiv_2609_22380.phi`, `Papers.arxiv_2609_22380.range_phi_eq_closure`,
  `Papers.arxiv_2609_22380.closure_permA_permB`,
  `Papers.arxiv_2609_22380.range_phi_eq_alternatingGroup`.

-/

public section

open scoped Pointwise

namespace Papers.arxiv_2609_22380

/-! ### Unique-Product Characterizations and Group-Ring Consequence -/

/-- A multiplicative type `G` with decidable equality satisfies `UniqueProds G` if and only if for
all nonempty finite subsets `A, B : Finset G`, some element `x ∈ A * B` admits a unique
factorization `p.1 * p.2 = x` with `p ∈ A ×ˢ B`. -/
theorem uniqueProds_iff_existsUnique_mul (G : Type*) [Mul G] [DecidableEq G] :
    UniqueProds G ↔ ∀ A B : Finset G, A.Nonempty → B.Nonempty →
      ∃ x ∈ A * B, ∃! p : G × G, p ∈ A ×ˢ B ∧ p.1 * p.2 = x := by
  refine ⟨fun h A B hA hB ↦ ?_, fun h ↦ ⟨fun {A B} hA hB ↦ ?_⟩⟩
  · obtain ⟨a0, ha0, b0, hb0, hum⟩ := h.uniqueMul_of_nonempty hA hB
    exact ⟨a0 * b0, Finset.mem_mul.mpr ⟨a0, ha0, b0, hb0, rfl⟩,
      (UniqueMul.iff_existsUnique ha0 hb0).mp hum⟩
  · obtain ⟨x, -, hx⟩ := h A B hA hB
    obtain ⟨a0, b0, ha0, hb0, hum⟩ := UniqueMul.exists_iff_exists_existsUnique.mpr ⟨x, hx⟩
    exact ⟨a0, ha0, b0, hb0, hum⟩

/-- Decidable-equality-free formulation of `uniqueProds_iff_existsUnique_mul` using the pointwise
product `(A : Set G) * (B : Set G)`. -/
theorem uniqueProds_iff_existsUnique_set_mul (G : Type*) [Mul G] :
    UniqueProds G ↔ ∀ A B : Finset G, A.Nonempty → B.Nonempty →
      ∃ x ∈ (A : Set G) * (B : Set G), ∃! p : G × G, p ∈ A ×ˢ B ∧ p.1 * p.2 = x := by
  refine ⟨fun h A B hA hB ↦ ?_, fun h ↦ ⟨fun {A B} hA hB ↦ ?_⟩⟩
  · obtain ⟨a0, ha0, b0, hb0, hum⟩ := h.uniqueMul_of_nonempty hA hB
    exact ⟨a0 * b0, Set.mul_mem_mul ha0 hb0, (UniqueMul.iff_existsUnique ha0 hb0).mp hum⟩
  · obtain ⟨x, -, hx⟩ := h A B hA hB
    obtain ⟨a0, b0, ha0, hb0, hum⟩ := UniqueMul.exists_iff_exists_existsUnique.mpr ⟨x, hx⟩
    exact ⟨a0, ha0, b0, hb0, hum⟩

/-- Over any field `K`, the group algebra `MonoidAlgebra K G` of a group `G` with unique products
has no zero divisors. -/
theorem noZeroDivisors_monoidAlgebra_of_uniqueProds (K G : Type*) [Field K] [Group G]
    [UniqueProds G] : NoZeroDivisors (MonoidAlgebra K G) :=
  inferInstance

/-! ### Presentation of Gardam's Group $\Gamma$ -/

/-- First defining relator $a b a^2 b^{-1} a^2 b^{-2}$ of Gardam's group in `FreeGroup (Fin 2)`,
where `0` represents $a$ and `1` represents $b$. -/
@[expose] def relator1 : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0) ^ 2 * (FreeGroup.of 1)⁻¹ *
    (FreeGroup.of 0) ^ 2 * ((FreeGroup.of 1) ^ 2)⁻¹

/-- Unfolding equation for `relator1`. -/
theorem relator1_def :
    relator1 =
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0) ^ 2 * (FreeGroup.of 1)⁻¹ *
        (FreeGroup.of 0) ^ 2 * ((FreeGroup.of 1) ^ 2)⁻¹ := rfl

/-- Evaluation of `FreeGroup.lift f` on `relator1`. -/
@[simp, grind =] theorem lift_relator1 {G : Type*} [Group G] (f : Fin 2 → G) :
    FreeGroup.lift f relator1 =
      f 0 * f 1 * (f 0) ^ 2 * (f 1)⁻¹ * (f 0) ^ 2 * ((f 1) ^ 2)⁻¹ := by
  simp [relator1_def]

/-- Second defining relator $a b^3 a b^4 a^{-1} b$ of Gardam's group in `FreeGroup (Fin 2)`,
where `0` represents $a$ and `1` represents $b$. -/
@[expose] def relator2 : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * (FreeGroup.of 1) ^ 3 * FreeGroup.of 0 * (FreeGroup.of 1) ^ 4 *
    (FreeGroup.of 0)⁻¹ * FreeGroup.of 1

/-- Unfolding equation for `relator2`. -/
theorem relator2_def :
    relator2 =
      FreeGroup.of 0 * (FreeGroup.of 1) ^ 3 * FreeGroup.of 0 * (FreeGroup.of 1) ^ 4 *
        (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 := rfl

/-- Evaluation of `FreeGroup.lift f` on `relator2`. -/
@[simp, grind =] theorem lift_relator2 {G : Type*} [Group G] (f : Fin 2 → G) :
    FreeGroup.lift f relator2 =
      f 0 * (f 1) ^ 3 * f 0 * (f 1) ^ 4 * (f 0)⁻¹ * f 1 := by
  simp [relator2_def]

/-- The two-element set of defining relators `{relator1, relator2}` of Gardam's group. -/
@[expose] def gardamRelators : Set (FreeGroup (Fin 2)) := {relator1, relator2}

/-- Unfolding equation for `gardamRelators`. -/
theorem gardamRelators_def : gardamRelators = {relator1, relator2} := rfl

/-- Membership characterization for `gardamRelators`. -/
@[simp, grind =] theorem mem_gardamRelators_iff {r : FreeGroup (Fin 2)} :
    r ∈ gardamRelators ↔ r = relator1 ∨ r = relator2 := by
  simp [gardamRelators_def]

/-- Gardam's group $\Gamma = \langle a, b \mid a b a^2 b^{-1} a^2 b^{-2},\;
a b^3 a b^4 a^{-1} b \rangle$, constructed as `PresentedGroup gardamRelators`. -/
abbrev Gamma : Type := PresentedGroup gardamRelators

/-- First canonical generator $a$ (the image of `0 : Fin 2`) of `Gamma`. -/
@[expose] def a : Gamma := PresentedGroup.of 0

/-- Unfolding equation for `a`. -/
theorem a_def : a = PresentedGroup.of 0 := rfl

/-- Second canonical generator $b$ (the image of `1 : Fin 2`) of `Gamma`. -/
@[expose] def b : Gamma := PresentedGroup.of 1

/-- Unfolding equation for `b`. -/
theorem b_def : b = PresentedGroup.of 1 := rfl

/-- First defining relation $a b a^2 b^{-1} a^2 b^{-2} = 1$ in `Gamma`. -/
theorem relator1_eq_one : a * b * a ^ 2 * b⁻¹ * a ^ 2 * (b ^ 2)⁻¹ = 1 := by
  have h : PresentedGroup.mk gardamRelators relator1 = 1 :=
    PresentedGroup.one_of_mem (mem_gardamRelators_iff.mpr (Or.inl rfl))
  have ha : PresentedGroup.mk gardamRelators (FreeGroup.of 0) = a := rfl
  have hb : PresentedGroup.mk gardamRelators (FreeGroup.of 1) = b := rfl
  simpa only [relator1_def, map_mul, map_pow, map_inv, ha, hb] using h

/-- Second defining relation $a b^3 a b^4 a^{-1} b = 1$ in `Gamma`. -/
theorem relator2_eq_one : a * b ^ 3 * a * b ^ 4 * a⁻¹ * b = 1 := by
  have h : PresentedGroup.mk gardamRelators relator2 = 1 :=
    PresentedGroup.one_of_mem (mem_gardamRelators_iff.mpr (Or.inr rfl))
  have ha : PresentedGroup.mk gardamRelators (FreeGroup.of 0) = a := rfl
  have hb : PresentedGroup.mk gardamRelators (FreeGroup.of 1) = b := rfl
  simpa only [relator2_def, map_mul, map_pow, map_inv, ha, hb] using h

/-- The generators `a` and `b` generate `Gamma`. -/
theorem closure_a_b : Subgroup.closure ({a, b} : Set Gamma) = ⊤ := by
  have hrange : Set.range (PresentedGroup.of : Fin 2 → Gamma) = {a, b} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      a_def, b_def]
    tauto
  rw [← hrange, PresentedGroup.closure_range_of]

/-! ### Signed-Word Evaluation and Universal Property -/

/-- Evaluation of a signed word `w : List (Fin 2 × Bool)` in `Gamma`, where `(0, true)` denotes
`a`, `(0, false)` denotes `a⁻¹`, `(1, true)` denotes `b`, and `(1, false)` denotes `b⁻¹`. -/
@[expose] def evalWord (w : List (Fin 2 × Bool)) : Gamma :=
  PresentedGroup.mk gardamRelators (FreeGroup.mk w)

/-- Unfolding equation for `evalWord`. -/
theorem evalWord_def (w : List (Fin 2 × Bool)) :
    evalWord w = PresentedGroup.mk gardamRelators (FreeGroup.mk w) := rfl

/-- The empty word evaluates to `1` in `Gamma`. -/
@[simp, grind =] theorem evalWord_nil : evalWord [] = 1 := by
  simp [evalWord_def, ← FreeGroup.one_eq_mk]

/-- Word concatenation evaluates to multiplication in `Gamma`. -/
@[simp, grind =] theorem evalWord_append (u v : List (Fin 2 × Bool)) :
    evalWord (u ++ v) = evalWord u * evalWord v := by
  rw [evalWord_def, ← FreeGroup.mul_mk, map_mul, ← evalWord_def, ← evalWord_def]

/-- Prepending a signed letter multiplies on the left by its single-letter evaluation. -/
theorem evalWord_cons (p : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    evalWord (p :: w) = evalWord [p] * evalWord w := by
  rw [← List.singleton_append, evalWord_append]

/-- Splitting off the leading signed letter of a word of length at least two. -/
@[simp, grind =] theorem evalWord_cons_cons (p q : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    evalWord (p :: q :: w) = evalWord [p] * evalWord (q :: w) :=
  evalWord_cons p (q :: w)

/-- Formal word inversion `FreeGroup.invRev` evaluates to group inversion in `Gamma`. -/
@[simp, grind =] theorem evalWord_invRev (w : List (Fin 2 × Bool)) :
    evalWord (FreeGroup.invRev w) = (evalWord w)⁻¹ := by
  rw [evalWord_def, ← FreeGroup.inv_mk, map_inv, ← evalWord_def]

/-- Evaluation of the positive letter `(0, true)` as `a`. -/
@[simp, grind =] theorem evalWord_a_pos : evalWord [(0, true)] = a := rfl

/-- Evaluation of the negative letter `(0, false)` as `a⁻¹`. -/
@[simp, grind =] theorem evalWord_a_neg : evalWord [(0, false)] = a⁻¹ := by
  change evalWord (FreeGroup.invRev [(0, true)]) = a⁻¹
  rw [evalWord_invRev, evalWord_a_pos]

/-- Evaluation of the positive letter `(1, true)` as `b`. -/
@[simp, grind =] theorem evalWord_b_pos : evalWord [(1, true)] = b := rfl

/-- Evaluation of the negative letter `(1, false)` as `b⁻¹`. -/
@[simp, grind =] theorem evalWord_b_neg : evalWord [(1, false)] = b⁻¹ := by
  change evalWord (FreeGroup.invRev [(1, true)]) = b⁻¹
  rw [evalWord_invRev, evalWord_b_pos]

/-- Universal homomorphism `Gamma →* G` sending `a ↦ ga` and `b ↦ gb` for any pair of elements in
a group `G` satisfying both defining relations of `Gamma`. -/
@[expose] def lift {G : Type*} [Group G] (ga gb : G)
    (h1 : ga * gb * ga ^ 2 * gb⁻¹ * ga ^ 2 * (gb ^ 2)⁻¹ = 1)
    (h2 : ga * gb ^ 3 * ga * gb ^ 4 * ga⁻¹ * gb = 1) : Gamma →* G :=
  PresentedGroup.toGroup (f := ![ga, gb]) fun _ hr ↦
    (mem_gardamRelators_iff.mp hr).elim
      (fun hr1 ↦ hr1 ▸ (lift_relator1 ![ga, gb]).trans h1)
      (fun hr2 ↦ hr2 ▸ (lift_relator2 ![ga, gb]).trans h2)

/-- Unfolding equation for `lift`. -/
theorem lift_def {G : Type*} [Group G] (ga gb : G)
    (h1 : ga * gb * ga ^ 2 * gb⁻¹ * ga ^ 2 * (gb ^ 2)⁻¹ = 1)
    (h2 : ga * gb ^ 3 * ga * gb ^ 4 * ga⁻¹ * gb = 1) :
    lift ga gb h1 h2 =
      PresentedGroup.toGroup (f := ![ga, gb]) fun _ hr ↦
        (mem_gardamRelators_iff.mp hr).elim
          (fun hr1 ↦ hr1 ▸ (lift_relator1 ![ga, gb]).trans h1)
          (fun hr2 ↦ hr2 ▸ (lift_relator2 ![ga, gb]).trans h2) := rfl

/-- Evaluation of `lift` on the generator `a`. -/
@[simp, grind =] theorem lift_a {G : Type*} [Group G] (ga gb : G)
    (h1 : ga * gb * ga ^ 2 * gb⁻¹ * ga ^ 2 * (gb ^ 2)⁻¹ = 1)
    (h2 : ga * gb ^ 3 * ga * gb ^ 4 * ga⁻¹ * gb = 1) :
    lift ga gb h1 h2 a = ga :=
  (PresentedGroup.toGroup.of (f := ![ga, gb]) _ (x := 0)).trans rfl

/-- Evaluation of `lift` on the generator `b`. -/
@[simp, grind =] theorem lift_b {G : Type*} [Group G] (ga gb : G)
    (h1 : ga * gb * ga ^ 2 * gb⁻¹ * ga ^ 2 * (gb ^ 2)⁻¹ = 1)
    (h2 : ga * gb ^ 3 * ga * gb ^ 4 * ga⁻¹ * gb = 1) :
    lift ga gb h1 h2 b = gb :=
  (PresentedGroup.toGroup.of (f := ![ga, gb]) _ (x := 1)).trans rfl

/-- Evaluation of `lift` on `evalWord w` as a list product of signed generator
images. -/
theorem lift_evalWord {G : Type*} [Group G] (ga gb : G)
    (h1 : ga * gb * ga ^ 2 * gb⁻¹ * ga ^ 2 * (gb ^ 2)⁻¹ = 1)
    (h2 : ga * gb ^ 3 * ga * gb ^ 4 * ga⁻¹ * gb = 1) (w : List (Fin 2 × Bool)) :
    lift ga gb h1 h2 (evalWord w) =
      (w.map fun p ↦ cond p.2 (![ga, gb] p.1) (![ga, gb] p.1)⁻¹).prod := rfl

/-- Two group homomorphisms out of `Gamma` are equal if they agree on `a` and `b`. -/
@[ext] theorem hom_ext {G : Type*} [Group G] {f g : Gamma →* G}
    (ha : f a = g a) (hb : f b = g b) : f = g :=
  PresentedGroup.ext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

/-! ### Abelianization and Surjection $\psi : \Gamma \to \mathbb{Z}/42\mathbb{Z}$ -/

/-- The $a$-exponent sum of `relator1` is $5$. -/
@[simp, grind =] theorem toAdd_exponentSum_relator1_zero :
    Multiplicative.toAdd (FreeGroup.exponentSum relator1) 0 = 5 := by
  simp [relator1_def]

/-- The $b$-exponent sum of `relator1` is $-2$. -/
@[simp, grind =] theorem toAdd_exponentSum_relator1_one :
    Multiplicative.toAdd (FreeGroup.exponentSum relator1) 1 = -2 := by
  simp [relator1_def]

/-- The $a$-exponent sum of `relator2` is $1$. -/
@[simp, grind =] theorem toAdd_exponentSum_relator2_zero :
    Multiplicative.toAdd (FreeGroup.exponentSum relator2) 0 = 1 := by
  simp [relator2_def]

/-- The $b$-exponent sum of `relator2` is $8$. -/
@[simp, grind =] theorem toAdd_exponentSum_relator2_one :
    Multiplicative.toAdd (FreeGroup.exponentSum relator2) 1 = 8 := by
  simp [relator2_def]

/-- The $2 \times 2$ relator exponent matrix $\begin{pmatrix} 5 & -2 \\ 1 & 8 \end{pmatrix}$ of
Gardam's presentation. -/
@[expose] def exponentMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 5
    | 0, 1 => -2
    | 1, 0 => 1
    | 1, 1 => 8

/-- Unfolding equation for `exponentMatrix`. -/
theorem exponentMatrix_def :
    exponentMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 5
      | 0, 1 => -2
      | 1, 0 => 1
      | 1, 1 => 8 := rfl

/-- The rows of `exponentMatrix` agree with the additive exponent-sum vectors of `relator1` and
`relator2`. -/
theorem exponentMatrix_eq_toAdd_exponentSum (i j : Fin 2) :
    exponentMatrix i j =
      Multiplicative.toAdd (FreeGroup.exponentSum (![relator1, relator2] i)) j := by
  fin_cases i <;> fin_cases j <;> simp [exponentMatrix_def]

/-- The relator exponent matrix has determinant $42$. -/
@[simp, grind =] theorem det_exponentMatrix : exponentMatrix.det = 42 := by
  rw [Matrix.det_fin_two]
  rfl

/-- Canonical homomorphism $\psi : \Gamma \to \mathrm{Multiplicative}(\mathrm{ZMod}\ 42)$ sending
$a \mapsto -8$ and $b \mapsto 1$. -/
@[expose] def psi : Gamma →* Multiplicative (ZMod 42) :=
  lift (Multiplicative.ofAdd (-8 : ZMod 42)) (Multiplicative.ofAdd (1 : ZMod 42))
    (by decide) (by decide)

/-- Unfolding equation for `psi`. -/
theorem psi_def :
    psi = lift (Multiplicative.ofAdd (-8 : ZMod 42)) (Multiplicative.ofAdd (1 : ZMod 42))
      (by decide) (by decide) := rfl

/-- Evaluation of `psi` on the generator `a`. -/
@[simp, grind =] theorem psi_a : psi a = Multiplicative.ofAdd (-8 : ZMod 42) :=
  lift_a _ _ _ _

/-- Evaluation of `psi` on the generator `b`. -/
@[simp, grind =] theorem psi_b : psi b = Multiplicative.ofAdd (1 : ZMod 42) :=
  lift_b _ _ _ _

/-- The homomorphism `psi : Gamma →* Multiplicative (ZMod 42)` is surjective since `psi b = 1`. -/
theorem psi_surjective : Function.Surjective psi := fun y ↦
  ⟨b ^ (Multiplicative.toAdd y).val, Multiplicative.toAdd.injective (by simp)⟩

private lemma ofMul_abelianization_a_eq :
    Additive.ofMul (Group.Abelianization.of a) = -(8 • Additive.ofMul (Group.Abelianization.of
      b)) := by
  have h2 : Additive.ofMul (Group.Abelianization.of (a * b ^ 3 * a * b ^ 4 * a⁻¹ * b)) = 0 := by
    rw [relator2_eq_one, map_one, ofMul_one]
  simp only [map_mul, map_pow, map_inv, ofMul_mul, ofMul_pow, ofMul_inv] at h2
  have hsum : Additive.ofMul (Group.Abelianization.of a) +
      8 • Additive.ofMul (Group.Abelianization.of b) = 0 := by
    rw [← h2]
    abel
  exact eq_neg_of_add_eq_zero_left hsum

private lemma zsmul_fortyTwo_ofMul_abelianization_b :
    (42 : ℤ) • Additive.ofMul (Group.Abelianization.of b) = 0 := by
  have h1 : Additive.ofMul (Group.Abelianization.of (a * b * a ^ 2 * b⁻¹ * a ^ 2 * (b ^ 2)⁻¹)) =
    0 := by
    rw [relator1_eq_one, map_one, ofMul_one]
  simp only [map_mul, map_pow, map_inv, ofMul_mul, ofMul_pow, ofMul_inv,
    ofMul_abelianization_a_eq] at h1
  have hneg : -((42 : ℤ) • Additive.ofMul (Group.Abelianization.of b)) = 0 := by
    rw [← h1]
    abel
  exact neg_eq_zero.mp hneg

private def abelianizationInvAddHom : ZMod 42 →+ Additive (Group.Abelianization Gamma) :=
  ZMod.lift 42 ⟨zmultiplesHom (Additive (Group.Abelianization Gamma))
    (Additive.ofMul (Group.Abelianization.of b)), zsmul_fortyTwo_ofMul_abelianization_b⟩

private def abelianizationInvHom : Multiplicative (ZMod 42) →* Group.Abelianization Gamma where
  toFun y := Additive.toMul (abelianizationInvAddHom (Multiplicative.toAdd y))
  map_one' := by simp
  map_mul' _ _ := by simp [toAdd_mul, map_add, toMul_add]

/-- Multiplicative isomorphism identifying `Group.Abelianization Gamma` with
`Multiplicative (ZMod 42)` via `a ↦ ofAdd (-8)` and `b ↦ ofAdd 1`. -/
noncomputable def abelianizationMulEquiv :
    Group.Abelianization Gamma ≃* Multiplicative (ZMod 42) :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift psi) abelianizationInvHom
    (Group.Abelianization.hom_ext _ _ <| hom_ext
      (by
        change Additive.toMul (abelianizationInvAddHom (-8 : ZMod 42)) = Group.Abelianization.of a
        apply Additive.ofMul.injective
        rw [ofMul_toMul, show (-8 : ZMod 42) = ((-8 : ℤ) : ZMod 42) by norm_num,
          abelianizationInvAddHom, ZMod.lift_coe, zmultiplesHom_apply, ofMul_abelianization_a_eq]
        abel)
      (by
        change Additive.toMul (abelianizationInvAddHom (1 : ZMod 42)) = Group.Abelianization.of b
        apply Additive.ofMul.injective
        rw [ofMul_toMul, show (1 : ZMod 42) = ((1 : ℤ) : ZMod 42) by norm_num,
          abelianizationInvAddHom, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]))
    (MonoidHom.ext fun y ↦ Multiplicative.toAdd.injective <| by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
      change Multiplicative.toAdd (Group.Abelianization.lift psi
        (Additive.toMul (abelianizationInvAddHom (Multiplicative.toAdd y)))) =
          Multiplicative.toAdd y
      rw [← hk, abelianizationInvAddHom, ZMod.lift_coe, zmultiplesHom_apply, toMul_zsmul, map_zpow,
        toMul_ofMul, Group.Abelianization.lift_apply_of, psi_b, toAdd_zpow, toAdd_ofAdd, zsmul_one])

/-- Evaluation of `abelianizationMulEquiv` on `Group.Abelianization.of a`. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_a :
    abelianizationMulEquiv (Group.Abelianization.of a) = Multiplicative.ofAdd (-8 : ZMod 42) := by
  change Group.Abelianization.lift psi (Group.Abelianization.of a) = _
  simp

/-- Evaluation of `abelianizationMulEquiv` on `Group.Abelianization.of b`. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_b :
    abelianizationMulEquiv (Group.Abelianization.of b) = Multiplicative.ofAdd (1 : ZMod 42) := by
  change Group.Abelianization.lift psi (Group.Abelianization.of b) = _
  simp

/-- Inverse evaluation of `abelianizationMulEquiv` on `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_ofAdd_one :
    abelianizationMulEquiv.symm (Multiplicative.ofAdd 1) = Group.Abelianization.of b :=
  abelianizationMulEquiv.injective (by simp)

/-- Additive isomorphism identifying `Additive (Group.Abelianization Gamma)` with `ZMod 42` via
`a ↦ -8` and `b ↦ 1`. -/
noncomputable def abelianizationAddEquiv : Additive (Group.Abelianization Gamma) ≃+ ZMod 42 where
  toFun x := Multiplicative.toAdd (abelianizationMulEquiv (Additive.toMul x))
  invFun z := Additive.ofMul (abelianizationMulEquiv.symm (Multiplicative.ofAdd z))
  left_inv x := by simp
  right_inv z := by simp
  map_add' x y := by simp [toMul_add, map_mul, toAdd_mul]

/-- Evaluation of `abelianizationAddEquiv` on the additive class of `a`. -/
@[simp, grind =] theorem abelianizationAddEquiv_ofMul_of_a :
    abelianizationAddEquiv (Additive.ofMul (Group.Abelianization.of a)) = (-8 : ZMod 42) := by
  change Multiplicative.toAdd
    (abelianizationMulEquiv (Additive.toMul (Additive.ofMul (Group.Abelianization.of a)))) = -8
  simp

/-- Evaluation of `abelianizationAddEquiv` on the additive class of `b`. -/
@[simp, grind =] theorem abelianizationAddEquiv_ofMul_of_b :
    abelianizationAddEquiv (Additive.ofMul (Group.Abelianization.of b)) = (1 : ZMod 42) := by
  change Multiplicative.toAdd
    (abelianizationMulEquiv (Additive.toMul (Additive.ofMul (Group.Abelianization.of b)))) = 1
  simp

/-- Inverse evaluation of `abelianizationAddEquiv` on `1 : ZMod 42`. -/
@[simp, grind =] theorem abelianizationAddEquiv_symm_one :
    abelianizationAddEquiv.symm 1 = Additive.ofMul (Group.Abelianization.of b) :=
  abelianizationAddEquiv.injective (by simp)

/-- Additive isomorphism identifying the relator-exponent quotient
`(Fin 2 →₀ ℤ) ⧸ ⟨exp(relator1), exp(relator2)⟩` with `ZMod 42`. -/
noncomputable def exponentQuotientAddEquiv :
    ((Fin 2 →₀ ℤ) ⧸ AddSubgroup.closure
      ((fun r ↦ Additive.ofMul (FreeGroup.exponentSum r)) '' gardamRelators)) ≃+ ZMod 42 :=
  (PresentedGroup.abelianizationFinsuppAddEquiv gardamRelators).symm.trans abelianizationAddEquiv

/-- The abelianization of `Gamma` has cardinality $42$. -/
@[simp, grind =] theorem card_abelianization : Nat.card (Group.Abelianization Gamma) = 42 :=
  (Nat.card_congr (Additive.ofMul.trans abelianizationAddEquiv.toEquiv)).trans (Nat.card_zmod 42)

/-! ### Alternating Quotient $\varphi : \Gamma \to \mathrm{Perm}(\mathrm{Fin}\ 4)$ onto $A_4$ -/

/-- Image $(0\;1\;2)$ of the generator $a$ in `Equiv.Perm (Fin 4)`, fixing `3`. -/
@[expose] def permA : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Unfolding equation for `permA`. -/
theorem permA_def : permA = Equiv.swap 0 1 * Equiv.swap 1 2 := rfl

/-- Image $(1\;3\;2)$ of the generator $b$ in `Equiv.Perm (Fin 4)`, fixing `0`. -/
@[expose] def permB : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 3 2

/-- Unfolding equation for `permB`. -/
theorem permB_def : permB = Equiv.swap 1 3 * Equiv.swap 3 2 := rfl

/-- The permutation `permA = (0 1 2)` is a $3$-cycle in `Equiv.Perm (Fin 4)`. -/
theorem isThreeCycle_permA : permA.IsThreeCycle := by
  rw [permA_def, Equiv.swap_comm 0 1]
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

/-- The permutation `permB = (1 3 2)` is a $3$-cycle in `Equiv.Perm (Fin 4)`. -/
theorem isThreeCycle_permB : permB.IsThreeCycle := by
  rw [permB_def, Equiv.swap_comm 1 3]
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

/-- The $3$-cycle `permA = (0 1 2)` fixes `3 : Fin 4`. -/
@[simp, grind =] theorem permA_three : permA 3 = 3 := by decide

/-- The $3$-cycle `permB = (1 3 2)` fixes `0 : Fin 4`. -/
@[simp, grind =] theorem permB_zero : permB 0 = 0 := by decide

/-- The permutation `permA` belongs to `alternatingGroup (Fin 4)`. -/
theorem permA_mem_alternatingGroup : permA ∈ alternatingGroup (Fin 4) :=
  isThreeCycle_permA.mem_alternatingGroup

/-- The permutation `permB` belongs to `alternatingGroup (Fin 4)`. -/
theorem permB_mem_alternatingGroup : permB ∈ alternatingGroup (Fin 4) :=
  isThreeCycle_permB.mem_alternatingGroup

/-- Canonical homomorphism $\varphi : \Gamma \to \mathrm{Perm}(\mathrm{Fin}\ 4)$ sending
$a \mapsto (0\;1\;2)$ (`permA`) and $b \mapsto (1\;3\;2)$ (`permB`). -/
@[expose] def phi : Gamma →* Equiv.Perm (Fin 4) :=
  lift permA permB (by decide) (by decide)

/-- Unfolding equation for `phi`. -/
theorem phi_def : phi = lift permA permB (by decide) (by decide) := rfl

/-- Evaluation of `phi` on the generator `a`. -/
@[simp, grind =] theorem phi_a : phi a = permA := lift_a _ _ _ _

/-- Evaluation of `phi` on the generator `b`. -/
@[simp, grind =] theorem phi_b : phi b = permB := lift_b _ _ _ _

/-- The image of `phi` is the subgroup of `Equiv.Perm (Fin 4)` generated by `permA` and `permB`. -/
theorem range_phi_eq_closure :
    phi.range = Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 4))) := by
  rw [phi.range_eq_map, ← closure_a_b, MonoidHom.map_closure, Set.image_pair, phi_a, phi_b]

/-- The $3$-cycles `permA = (0 1 2)` and `permB = (1 3 2)` generate `alternatingGroup (Fin 4)`. -/
theorem closure_permA_permB :
    Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 4))) = alternatingGroup (Fin 4) := by
  refine le_antisymm
    ((Subgroup.closure_le (K := alternatingGroup (Fin 4))).mpr
      (Set.pair_subset_iff.mpr ⟨permA_mem_alternatingGroup, permB_mem_alternatingGroup⟩)) ?_
  let S : Finset (Equiv.Perm (Fin 4)) :=
    {1, permA, permA ^ 2, permB, permB ^ 2, permA * permB ^ 2, permB ^ 2 * permA,
      permA ^ 2 * permB ^ 2 * permA⁻¹, permA * permB * permA⁻¹, permA * permB ^ 2 * permA⁻¹,
      permA⁻¹ * permB * permA, permA⁻¹ * permB ^ 2 * permA}
  have hS_cover : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 → σ ∈ S := by decide
  have ha : permA ∈ Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 4))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : permB ∈ Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 4))) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  intro σ hσ
  have hmem := hS_cover σ (Equiv.Perm.mem_alternatingGroup.mp hσ)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact ha
  · exact pow_mem ha 2
  · exact hb
  · exact pow_mem hb 2
  · exact mul_mem ha (pow_mem hb 2)
  · exact mul_mem (pow_mem hb 2) ha
  · exact mul_mem (mul_mem (pow_mem ha 2) (pow_mem hb 2)) (inv_mem ha)
  · exact mul_mem (mul_mem ha hb) (inv_mem ha)
  · exact mul_mem (mul_mem ha (pow_mem hb 2)) (inv_mem ha)
  · exact mul_mem (mul_mem (inv_mem ha) hb) ha
  · exact mul_mem (mul_mem (inv_mem ha) (pow_mem hb 2)) ha

/-- The image of $\varphi : \Gamma \to \mathrm{Perm}(\mathrm{Fin}\ 4)$ is the alternating group
$A_4$. -/
theorem range_phi_eq_alternatingGroup : phi.range = alternatingGroup (Fin 4) :=
  range_phi_eq_closure.trans closure_permA_permB

end Papers.arxiv_2609_22380

end
