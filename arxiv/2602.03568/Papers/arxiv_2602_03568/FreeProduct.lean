module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhabrata Das, Partha Sarathi Ghosh,
   "Stability of Haagerup property under graph product", arXiv:2602.03568,
   https://arxiv.org/abs/2602.03568, DOI: https://doi.org/10.1007/s00013-023-01904-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.HaagerupProperty.Basic
public import PaperLib.GroupTheory.Amenable.HaagerupProperty.Characterization
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2602_03568.GraphProductWords

import Mathlib.Data.Set.Finite.List

/-!
# The Haagerup Property for Free Products of Groups

This module formalizes the Bass–Serre coset Hilbert direct sum, left-invariant squared-distance
kernel, proper conditionally negative-definite functional $\phi = l_r + \tilde{\phi}$, and general
free-product stability of `TauCeti.HasHaagerupProperty` for `A ∗ B` (`Monoid.Coprod A B`) from
Section 4.1 (`\subsection*{Haagerup property for free product}`) of S. Das and P. S. Ghosh,
*Stability of Haagerup Property under Graph Product* (`arXiv:2602.03568v1`).

## Main declarations

- **Free-product / edgeless graph-product bridge**:
  `Papers.arxiv_2602_03568.coprodEquivBotGraphProduct`,
  `Papers.arxiv_2602_03568.BassSerreCoset`,
  `Papers.arxiv_2602_03568.bassSerreCosetEquivStarCoset`.
- **Bass–Serre Hilbert direct sum and normal-form map**:
  `Papers.arxiv_2602_03568.freeProdFiber`, `Papers.arxiv_2602_03568.FreeProdHilbertSpace`,
  `Papers.arxiv_2602_03568.starCosetFiberVec`, `Papers.arxiv_2602_03568.freeProdHilbertMap`,
  `Papers.arxiv_2602_03568.freeProdHilbertMap_one`,
  `Papers.arxiv_2602_03568.freeProdHilbertMap_evalWord_of_isReducedWord`.
- **Left-invariant squared-distance kernel**:
  `Papers.arxiv_2602_03568.freeProdKernel`,
  `Papers.arxiv_2602_03568.freeProdKernel_mul_left`,
  `Papers.arxiv_2602_03568.freeProdKernel_eq_inv_mul_one`.
- **Proper conditionally negative-definite functional, augmented realization, and stability**:
  `Papers.arxiv_2602_03568.freeProdTildePhi`,
  `Papers.arxiv_2602_03568.freeProdReducedLength`,
  `Papers.arxiv_2602_03568.freeProdPhi`,
  `Papers.arxiv_2602_03568.isProperSymmetricCND_freeProdPhi`,
  `Papers.arxiv_2602_03568.freeProd_unaugmented_not_isHaagerupRealization_int`,
  `Papers.arxiv_2602_03568.FreeProdAugmentedHilbertSpace`,
  `Papers.arxiv_2602_03568.freeProdAugmentedHilbertMap`,
  `Papers.arxiv_2602_03568.isHaagerupRealization_freeProdPhi_augmented`,
  `Papers.arxiv_2602_03568.freeProd_hasHaagerupProperty`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2602.03568v1`),
Section 4.1 (`\subsection*{Haagerup property for free product}`, lines 278–314):

- Bass–Serre coset index set $T = (G / A) \sqcup (G / B)$, identification of $A * B$ with the
  two-vertex edgeless graph product (`main.tex:279, 281, 318`), and Hilbert sum
  $\mathcal{H} = \bigoplus_{t \in T} \mathcal{H}_t$:
  `Papers.arxiv_2602_03568.coprodEquivBotGraphProduct`,
  `Papers.arxiv_2602_03568.BassSerreCoset`,
  `Papers.arxiv_2602_03568.bassSerreCosetEquivStarCoset`,
  `Papers.arxiv_2602_03568.freeProdFiber`,
  `Papers.arxiv_2602_03568.FreeProdHilbertSpace`.
- Equation (4) (`\label{definition of R}`, `main.tex:282–289`):
  `Papers.arxiv_2602_03568.freeProdHilbertMap`,
  `Papers.arxiv_2602_03568.freeProdHilbertMap_one`,
  `Papers.arxiv_2602_03568.freeProdHilbertMap_evalWord_of_isReducedWord`.
- Lemma 4.1 (`\label{group inv kernel in free product}`, `main.tex:290–309`):
  `Papers.arxiv_2602_03568.freeProdKernel`,
  `Papers.arxiv_2602_03568.freeProdKernel_mul_left`,
  `Papers.arxiv_2602_03568.freeProdKernel_eq_inv_mul_one`.
- Proper conditionally negative-definite sum $\phi(g) = l_r(g) + \tilde{\phi}(g)$, augmented
  Hilbert realization, and Haagerup property for $A * B$ (`main.tex:311–314`):
  `Papers.arxiv_2602_03568.freeProdTildePhi`,
  `Papers.arxiv_2602_03568.freeProdReducedLength`,
  `Papers.arxiv_2602_03568.freeProdPhi`,
  `Papers.arxiv_2602_03568.isProperSymmetricCND_freeProdPhi`,
  `Papers.arxiv_2602_03568.freeProd_unaugmented_not_isHaagerupRealization_int`,
  `Papers.arxiv_2602_03568.FreeProdAugmentedHilbertSpace`,
  `Papers.arxiv_2602_03568.freeProdAugmentedHilbertMap`,
  `Papers.arxiv_2602_03568.isHaagerupRealization_freeProdPhi_augmented`,
  `Papers.arxiv_2602_03568.freeProd_hasHaagerupProperty`.

## Formalization Notes

- **Section 4.1, line 313 (`arXiv:2602.03568v1`)**: After defining
  $\phi(g) := l_r(g) + \tilde{\phi}(g)$ to ensure properness, line 313 states
  "Therefore $(G, \phi, \mathcal{H}, R)$ is a Haagerup tuple", where $(\mathcal{H}, R)$ is the
  Hilbert sum and map from Equation (4). Because $\|R(g) - R(h)\|^2 = \tilde{\phi}(h^{-1} g)$, the
  unaugmented pair $(\mathcal{H}, R)$ realizes $\tilde{\phi} = \phi - l_r$ rather than $\phi$; on
  `(Multiplicative ℤ) ∗ (Multiplicative ℤ)` with $R_{\mathbb{Z}}(n) = n$ and
  $\phi_{\mathbb{Z}}(n) = n^2$, `freeProd_unaugmented_not_isHaagerupRealization_int` shows that at
  $g = \iota_1(1)$, $\phi(g) = 2$ whereas $\|R(g) - R(1)\|^2 = 1$. Both
  `isProperSymmetricCND_freeProdPhi` ($\phi$ is proper, symmetric, and conditionally negative
  definite) and `isHaagerupRealization_freeProdPhi_augmented` (taking the $\ell^2$ orthogonal sum
  with the scaled Reckwerdt wallspace feature map realizing $l_r$) hold unconditionally.
-/

public section

namespace Papers.arxiv_2602_03568

open Filter Monoid.Coprod Set Topology
open PaperLib
open scoped ENNReal NNReal Papers.arxiv_2602_03568

/-- Pointwise `Group` instance on the two-vertex family `Bool.rec A B : Bool → Type u_bool`. -/
@[reducible] local instance instGroupBoolRec.{u_bool} {A B : Type u_bool} [Group A] [Group B] :
    ∀ b : Bool, Group (Bool.rec A B b)
  | false => ‹Group A›
  | true => ‹Group B›

/-! ### Bridge between `A ∗ B` and `(⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B)` -/

section BotGraphProductBridge
universe u

/-- Canonical group isomorphism between the binary free product `A ∗ B` and the graph product
`(⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B)` over the edgeless two-vertex graph. -/
@[expose] def coprodEquivBotGraphProduct (A B : Type u) [Group A] [Group B] :
    (A ∗ B) ≃* (⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) false)
      (SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) true))
    (SimpleGraph.GraphProduct.lift
      (Bool.rec (Monoid.Coprod.inl (M := A) (N := B)) (Monoid.Coprod.inr (M := A) (N := B)))
      fun _ _ h ↦ ((SimpleGraph.bot_adj _ _).mp h).elim)
    (Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp) (MonoidHom.ext fun _ ↦ by simp))
    (SimpleGraph.GraphProduct.hom_ext' fun v _ ↦ by cases v <;> simp)

/-- `coprodEquivBotGraphProduct A B` maps `inl a` to the vertex generator at `false`. -/
@[simp, grind =]
theorem coprodEquivBotGraphProduct_inl {A B : Type u} [Group A] [Group B] (a : A) :
    coprodEquivBotGraphProduct A B (Monoid.Coprod.inl a) =
      SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) false a := by rfl

/-- `coprodEquivBotGraphProduct A B` maps `inr b` to the vertex generator at `true`. -/
@[simp, grind =]
theorem coprodEquivBotGraphProduct_inr {A B : Type u} [Group A] [Group B] (b : B) :
    coprodEquivBotGraphProduct A B (Monoid.Coprod.inr b) =
      SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) true b := by rfl

/-- `(coprodEquivBotGraphProduct A B).symm` maps the vertex generator at `false` to `inl a`. -/
@[simp, grind =]
theorem coprodEquivBotGraphProduct_symm_of_false {A B : Type u} [Group A] [Group B] (a : A) :
    (coprodEquivBotGraphProduct A B).symm
        (SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) false a) =
      Monoid.Coprod.inl a := by
  simp [coprodEquivBotGraphProduct]

/-- `(coprodEquivBotGraphProduct A B).symm` maps the vertex generator at `true` to `inr b`. -/
@[simp, grind =]
theorem coprodEquivBotGraphProduct_symm_of_true {A B : Type u} [Group A] [Group B] (b : B) :
    (coprodEquivBotGraphProduct A B).symm
        (SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) true b) =
      Monoid.Coprod.inr b := by
  simp [coprodEquivBotGraphProduct]

private lemma induction_left_coprod {A B : Type u} [Group A] [Group B]
    {motive : A ∗ B → Prop} (g : A ∗ B) (one : motive 1)
    (mul_inl : ∀ (a : A) (y : A ∗ B), motive y → motive (Monoid.Coprod.inl a * y))
    (mul_inr : ∀ (b : B) (y : A ∗ B), motive y → motive (Monoid.Coprod.inr b * y)) :
    motive g := by
  let e := coprodEquivBotGraphProduct A B
  have h : motive (e.symm (e g)) := by
    generalize e g = x
    induction x using SimpleGraph.GraphProduct.induction_left with
    | one => simpa only [map_one] using one
    | mul_of v a y ih =>
        rw [map_mul]
        cases v with
        | false =>
            dsimp only at a
            rw [show e.symm (SimpleGraph.GraphProduct.of ⊥ _ false a) = Monoid.Coprod.inl a from
              coprodEquivBotGraphProduct_symm_of_false a]
            exact mul_inl a (e.symm y) ih
        | true =>
            dsimp only at a
            rw [show e.symm (SimpleGraph.GraphProduct.of ⊥ _ true a) = Monoid.Coprod.inr a from
              coprodEquivBotGraphProduct_symm_of_true a]
            exact mul_inr a (e.symm y) ih
  simpa only [e, MulEquiv.symm_apply_apply] using h

private lemma starSubgroup_bot_eq_range_of {V : Type*} (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    starSubgroup (⊥ : SimpleGraph V) G v =
      (SimpleGraph.GraphProduct.of (⊥ : SimpleGraph V) G v).range := by
  apply le_antisymm
  · intro x hx
    rw [starSubgroup_def] at hx
    have hproj : SimpleGraph.GraphProduct.parabolicProj (⊥ : SimpleGraph V) G
        (insert v ((⊥ : SimpleGraph V).neighborSet v)) x = x :=
      SimpleGraph.GraphProduct.mem_parabolicSubgroup_iff_parabolicProj_eq.mp hx
    have hset : insert v ((⊥ : SimpleGraph V).neighborSet v) = {v} := by simp
    rw [hset] at hproj
    rw [← hproj]
    clear hx hproj hset
    induction x using SimpleGraph.GraphProduct.induction_left with
    | one => simp
    | mul_of u g y ih =>
        rw [map_mul]
        classical
        by_cases huv : u = v
        · subst huv
          rw [SimpleGraph.GraphProduct.parabolicProj_of_mem (Set.mem_singleton u)]
          exact Subgroup.mul_mem _ ⟨g, rfl⟩ ih
        · rw [SimpleGraph.GraphProduct.parabolicProj_of_notMem
            (by simpa only [Set.mem_singleton_iff] using huv), one_mul]
          exact ih
  · rintro _ ⟨g, rfl⟩
    exact of_mem_starSubgroup_self v g

private lemma mem_range_inl_iff_mem_starSubgroup_false {A B : Type u} [Group A] [Group B]
    (x : A ∗ B) :
    x ∈ (Monoid.Coprod.inl (M := A) (N := B)).range ↔
      coprodEquivBotGraphProduct A B x ∈
        starSubgroup (⊥ : SimpleGraph Bool) (Bool.rec A B) false := by
  rw [starSubgroup_bot_eq_range_of]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  have hsymm := congrArg (coprodEquivBotGraphProduct A B).symm ha
  rw [MulEquiv.symm_apply_apply,
    show (coprodEquivBotGraphProduct A B).symm (SimpleGraph.GraphProduct.of ⊥ _ false a) =
      Monoid.Coprod.inl a from coprodEquivBotGraphProduct_symm_of_false a] at hsymm
  exact hsymm

private lemma mem_range_inr_iff_mem_starSubgroup_true {A B : Type u} [Group A] [Group B]
    (x : A ∗ B) :
    x ∈ (Monoid.Coprod.inr (M := A) (N := B)).range ↔
      coprodEquivBotGraphProduct A B x ∈
        starSubgroup (⊥ : SimpleGraph Bool) (Bool.rec A B) true := by
  rw [starSubgroup_bot_eq_range_of]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, by rw [← hb]; rfl⟩, fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩⟩
  have hsymm := congrArg (coprodEquivBotGraphProduct A B).symm hb
  rw [MulEquiv.symm_apply_apply,
    show (coprodEquivBotGraphProduct A B).symm (SimpleGraph.GraphProduct.of ⊥ _ true b) =
      Monoid.Coprod.inr b from coprodEquivBotGraphProduct_symm_of_true b] at hsymm
  exact hsymm

/-- Disjoint union `((A ∗ B) ⧸ A) ⊕ ((A ∗ B) ⧸ B)` of left coset spaces indexing the vertices of
the Bass–Serre tree of `A ∗ B`. -/
abbrev BassSerreCoset (A B : Type u) [Group A] [Group B] : Type u :=
  ((A ∗ B) ⧸ (Monoid.Coprod.inl (M := A) (N := B)).range) ⊕
    ((A ∗ B) ⧸ (Monoid.Coprod.inr (M := A) (N := B)).range)

/-- Canonical bijection between `BassSerreCoset A B` and the star-coset space
`StarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B)`. -/
@[expose] def bassSerreCosetEquivStarCoset (A B : Type u) [Group A] [Group B] :
    BassSerreCoset A B ≃
      StarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B) where
  toFun
    | .inl q =>
        ⟨false, Quotient.congr (coprodEquivBotGraphProduct A B).toEquiv
          (fun x y ↦ by
            rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
              mem_range_inl_iff_mem_starSubgroup_false, map_mul, map_inv]; rfl) q⟩
    | .inr q =>
        ⟨true, Quotient.congr (coprodEquivBotGraphProduct A B).toEquiv
          (fun x y ↦ by
            rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
              mem_range_inr_iff_mem_starSubgroup_true, map_mul, map_inv]; rfl) q⟩
  invFun
    | ⟨false, q⟩ =>
        .inl ((Quotient.congr (coprodEquivBotGraphProduct A B).toEquiv
          (fun x y ↦ by
            rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
              mem_range_inl_iff_mem_starSubgroup_false, map_mul, map_inv]; rfl)).symm q)
    | ⟨true, q⟩ =>
        .inr ((Quotient.congr (coprodEquivBotGraphProduct A B).toEquiv
          (fun x y ↦ by
            rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
              mem_range_inr_iff_mem_starSubgroup_true, map_mul, map_inv]; rfl)).symm q)
  left_inv
    | .inl q => congrArg Sum.inl (Equiv.symm_apply_apply _ q)
    | .inr q => congrArg Sum.inr (Equiv.symm_apply_apply _ q)
  right_inv
    | ⟨false, q⟩ => Sigma.ext rfl (heq_of_eq (Equiv.apply_symm_apply _ q))
    | ⟨true, q⟩ => Sigma.ext rfl (heq_of_eq (Equiv.apply_symm_apply _ q))
end BotGraphProductBridge

/-! ### Bass–Serre Hilbert direct sum and normal-form map -/

section HilbertDirectSum
universe u v

/-- Fiber family on `BassSerreCoset A B` assigning `HA` to `(A ∗ B) ⧸ A` cosets and `HB` to
`(A ∗ B) ⧸ B` cosets. -/
@[expose] def freeProdFiber {A B : Type u} [Group A] [Group B] (HA HB : Type v) :
    BassSerreCoset A B → Type v :=
  Sum.elim (fun _ ↦ HA) (fun _ ↦ HB)

/-- Definitional unfolding of `freeProdFiber`. -/
theorem freeProdFiber_def {A B : Type u} [Group A] [Group B] (HA HB : Type v) :
    freeProdFiber (A := A) (B := B) HA HB = Sum.elim (fun _ ↦ HA) (fun _ ↦ HB) := by rfl

/-- Pointwise `NormedAddCommGroup` structure on `freeProdFiber HA HB`. -/
scoped instance instNormedAddCommGroupFreeProdFiber {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB] :
    ∀ t : BassSerreCoset A B, NormedAddCommGroup (freeProdFiber (A := A) (B := B) HA HB t)
  | .inl _ => ‹NormedAddCommGroup HA›
  | .inr _ => ‹NormedAddCommGroup HB›

/-- Pointwise real `InnerProductSpace` structure on `freeProdFiber HA HB`. -/
scoped instance instInnerProductSpaceFreeProdFiber {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB] :
    ∀ t : BassSerreCoset A B, InnerProductSpace ℝ (freeProdFiber (A := A) (B := B) HA HB t)
  | .inl _ => ‹InnerProductSpace ℝ HA›
  | .inr _ => ‹InnerProductSpace ℝ HB›

/-- Pointwise `CompleteSpace` structure on `freeProdFiber HA HB`. -/
scoped instance instCompleteSpaceFreeProdFiber {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [CompleteSpace HB] :
    ∀ t : BassSerreCoset A B, CompleteSpace (freeProdFiber (A := A) (B := B) HA HB t)
  | .inl _ => ‹CompleteSpace HA›
  | .inr _ => ‹CompleteSpace HB›

/-- Bass–Serre $\ell^2$ direct sum $\mathcal{H} = \bigoplus_{t \in T} \mathcal{H}_t$ over
`BassSerreCoset A B`. -/
abbrev FreeProdHilbertSpace (A B : Type u) [Group A] [Group B] (HA HB : Type v)
    [NormedAddCommGroup HA] [NormedAddCommGroup HB] : Type (max u v) :=
  lp (freeProdFiber (A := A) (B := B) HA HB) 2

/-- Evaluates `RA` on `false`-star-coset syllables and `RB` on `true`-star-coset syllables, landing
in the corresponding fiber of `freeProdFiber HA HB`. -/
@[expose] def starCosetFiberVec {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    (RA : A → HA) (RB : B → HB) :
    ∀ u : StarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B),
      Bool.rec A B u.1 →
        freeProdFiber (A := A) (B := B) HA HB ((bassSerreCosetEquivStarCoset A B).symm u)
  | ⟨false, _⟩, a => RA a
  | ⟨true, _⟩, b => RB b

private noncomputable def freeProdCoord {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    (RA : A → HA) (RB : B → HB) (g : A ∗ B) :
    ∀ t : BassSerreCoset A B, freeProdFiber (A := A) (B := B) HA HB t
  | .inl q =>
      RA (cosetSyllable (coprodEquivBotGraphProduct A B g)
        (bassSerreCosetEquivStarCoset A B (.inl q)))
  | .inr q =>
      RB (cosetSyllable (coprodEquivBotGraphProduct A B g)
        (bassSerreCosetEquivStarCoset A B (.inr q)))

private lemma memℓp_freeProdCoord {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) :
    Memℓp (freeProdCoord RA RB g) 2 := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  have hfin := (finite_support_cosetSyllable
    (coprodEquivBotGraphProduct A B g)).preimage (bassSerreCosetEquivStarCoset A B).injective.injOn
  refine hfin.subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq] at ht
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro h1; apply ht
  cases t with
  | inl q => dsimp only [freeProdCoord]; rw [h1]; exact hA0
  | inr q => dsimp only [freeProdCoord]; rw [h1]; exact hB0

/-- Normal-form Hilbert map $R : A * B \to \bigoplus_{t \in T} \mathcal{H}_t$ placing the vector
image of each normal-form syllable at its corresponding left-coset coordinate in
`BassSerreCoset A B`. -/
noncomputable def freeProdHilbertMap {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) :
    FreeProdHilbertSpace A B HA HB :=
  ⟨freeProdCoord RA RB g, memℓp_freeProdCoord RA RB hA0 hB0 g⟩

/-- Evaluation of `freeProdHilbertMap` on `.inl` cosets. -/
@[simp, grind =]
theorem freeProdHilbertMap_apply_inl {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B)
    (q : (A ∗ B) ⧸ (Monoid.Coprod.inl (M := A) (N := B)).range) :
    (freeProdHilbertMap RA RB hA0 hB0 g : ∀ t, freeProdFiber HA HB t) (.inl q) =
      RA (cosetSyllable (coprodEquivBotGraphProduct A B g)
        (bassSerreCosetEquivStarCoset A B (.inl q))) := by rfl

/-- Evaluation of `freeProdHilbertMap` on `.inr` cosets. -/
@[simp, grind =]
theorem freeProdHilbertMap_apply_inr {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B)
    (q : (A ∗ B) ⧸ (Monoid.Coprod.inr (M := A) (N := B)).range) :
    (freeProdHilbertMap RA RB hA0 hB0 g : ∀ t, freeProdFiber HA HB t) (.inr q) =
      RB (cosetSyllable (coprodEquivBotGraphProduct A B g)
        (bassSerreCosetEquivStarCoset A B (.inr q))) := by rfl

/-- At the identity `1 : A ∗ B`, `freeProdHilbertMap` evaluates to `0`. -/
@[simp, grind =]
theorem freeProdHilbertMap_one {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) :
    freeProdHilbertMap RA RB hA0 hB0 1 = 0 := by
  ext t
  cases t with
  | inl q =>
      simp only [freeProdHilbertMap_apply_inl, map_one, cosetSyllable_one]
      exact hA0
  | inr q =>
      simp only [freeProdHilbertMap_apply_inr, map_one, cosetSyllable_one]
      exact hB0

private lemma freeProdHilbertMap_eval_syllable {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    (s : SimpleGraph.GraphProduct.Syllable (Bool.rec A B))
    (q : (⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B) ⧸
      starSubgroup (⊥ : SimpleGraph Bool) (Bool.rec A B) s.1)
    (x : (⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B))
    (hcos : cosetSyllable x ⟨s.1, q⟩ = s.2.1)
    (g : A ∗ B) (hg : coprodEquivBotGraphProduct A B g = x) :
    (freeProdHilbertMap RA RB hA0 hB0 g : ∀ t, freeProdFiber HA HB t)
      ((bassSerreCosetEquivStarCoset A B).symm ⟨s.1, q⟩) =
      starCosetFiberVec RA RB ⟨s.1, q⟩ s.2.1 := by
  rcases s with ⟨v, a, ha⟩
  cases v with
  | false =>
      let q' : (A ∗ B) ⧸ (Monoid.Coprod.inl (M := A) (N := B)).range :=
        ((Quotient.congr (coprodEquivBotGraphProduct A B).toEquiv
          (fun x y ↦ by
            rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
              mem_range_inl_iff_mem_starSubgroup_false, map_mul, map_inv]; rfl)).symm q)
      have heq : bassSerreCosetEquivStarCoset A B (.inl q') = ⟨false, q⟩ :=
        Equiv.apply_symm_apply (bassSerreCosetEquivStarCoset A B) ⟨false, q⟩
      have hq_snd : (bassSerreCosetEquivStarCoset A B (.inl q')).2 = q :=
        eq_of_heq (Sigma.mk.inj heq).2
      dsimp only [starCosetFiberVec] at hcos ⊢
      change (freeProdHilbertMap RA RB hA0 hB0 g : ∀ t, freeProdFiber HA HB t) (.inl q') = RA a
      rw [freeProdHilbertMap_apply_inl, hg]
      change RA (cosetSyllable x
        ⟨false, (bassSerreCosetEquivStarCoset A B (.inl q')).2⟩) = RA a
      rw [hq_snd, hcos]
  | true =>
      let q' : (A ∗ B) ⧸ (Monoid.Coprod.inr (M := A) (N := B)).range :=
        ((Quotient.congr (coprodEquivBotGraphProduct A B).toEquiv
          (fun x y ↦ by
            rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
              mem_range_inr_iff_mem_starSubgroup_true, map_mul, map_inv]; rfl)).symm q)
      have heq : bassSerreCosetEquivStarCoset A B (.inr q') = ⟨true, q⟩ :=
        Equiv.apply_symm_apply (bassSerreCosetEquivStarCoset A B) ⟨true, q⟩
      have hq_snd : (bassSerreCosetEquivStarCoset A B (.inr q')).2 = q :=
        eq_of_heq (Sigma.mk.inj heq).2
      dsimp only [starCosetFiberVec] at hcos ⊢
      change (freeProdHilbertMap RA RB hA0 hB0 g : ∀ t, freeProdFiber HA HB t) (.inr q') = RB a
      rw [freeProdHilbertMap_apply_inr, hg]
      change RB (cosetSyllable x
        ⟨true, (bassSerreCosetEquivStarCoset A B (.inr q')).2⟩) = RB a
      rw [hq_snd, hcos]

/-- **Normal-form direct-sum decomposition of `freeProdHilbertMap`.** Whenever `W` is an
alternating reduced syllable word evaluating to `coprodEquivBotGraphProduct A B g`, using
decidability on `BassSerreCoset A B` for `lp.single`, `freeProdHilbertMap RA RB hA0 hB0 g`
decomposes as the finite orthogonal sum over `i : Fin W.length` of the `i`-th syllable vector
placed in fiber `(bassSerreCosetEquivStarCoset A B).symm (wordStarCoset ⊥ W i)`. -/
theorem freeProdHilbertMap_evalWord_of_isReducedWord {A B : Type u} [Group A] [Group B]
    [DecidableEq (BassSerreCoset A B)]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    {W : List (SimpleGraph.GraphProduct.Syllable (Bool.rec A B))}
    (hW : SimpleGraph.GraphProduct.IsReducedWord (⊥ : SimpleGraph Bool) W) {g : A ∗ B}
    (hg : coprodEquivBotGraphProduct A B g = SimpleGraph.GraphProduct.evalWord ⊥ W) :
    freeProdHilbertMap RA RB hA0 hB0 g =
      ∑ i : Fin W.length,
        lp.single 2
          ((bassSerreCosetEquivStarCoset A B).symm
            (wordStarCoset (⊥ : SimpleGraph Bool) W i))
          (starCosetFiberVec RA RB
            (wordStarCoset (⊥ : SimpleGraph Bool) W i) (W[i]).2.1) := by
  let e := bassSerreCosetEquivStarCoset A B
  ext t
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.coeFn_single]
  by_cases hmem : e t ∈ Set.range (wordStarCoset (⊥ : SimpleGraph Bool) W)
  · obtain ⟨i₀, hi₀⟩ := hmem
    have ht_eq :
        e.symm (wordStarCoset (⊥ : SimpleGraph Bool) W i₀) = t := by
      rw [hi₀]; exact e.symm_apply_apply t
    rw [Finset.sum_eq_single i₀]
    · subst ht_eq
      rw [Pi.single_eq_same]
      exact freeProdHilbertMap_eval_syllable RA RB hA0 hB0 (W[i₀])
        (wordStarCoset (⊥ : SimpleGraph Bool) W i₀).2
        (SimpleGraph.GraphProduct.evalWord ⊥ W)
        (cosetSyllable_evalWord_wordStarCoset_of_isReducedWord hW i₀)
        g hg
    · intro i _ hne
      refine Pi.single_eq_of_ne (fun h ↦ hne ?_) _
      apply wordStarCoset_injective_of_isReducedWord hW
      have h' := congrArg e h
      simpa only [e, Equiv.apply_symm_apply, hi₀] using h'.symm
    · intro hi₀_univ; exact absurd (Finset.mem_univ i₀) hi₀_univ
  · have hzero_rhs : (∑ i : Fin W.length, Pi.single
        (e.symm (wordStarCoset (⊥ : SimpleGraph Bool) W i))
        (starCosetFiberVec RA RB
          (wordStarCoset (⊥ : SimpleGraph Bool) W i) (W[i]).2.1) t) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun h ↦ hmem ⟨i, ?_⟩) _
      have h' := congrArg e h
      simpa only [e, Equiv.apply_symm_apply] using h'.symm
    rw [hzero_rhs]
    have h1 := cosetSyllable_evalWord_eq_one_of_notMem_range hmem
    cases t with
    | inl q => rw [freeProdHilbertMap_apply_inl, hg]; dsimp only [e] at h1; rw [h1]; exact hA0
    | inr q => rw [freeProdHilbertMap_apply_inr, hg]; dsimp only [e] at h1; rw [h1]; exact hB0
end HilbertDirectSum

/-! ### Left-invariant squared-distance kernel on `A ∗ B` -/

section LeftInvariantKernel
universe u v

/-- Squared-distance kernel $k(g, h) = \|R(g) - R(h)\|^2$ on `A ∗ B` induced by
`freeProdHilbertMap`. -/
noncomputable def freeProdKernel {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g h : A ∗ B) : ℝ :=
  ‖freeProdHilbertMap RA RB hA0 hB0 g - freeProdHilbertMap RA RB hA0 hB0 h‖ ^ 2

/-- Definitional unfolding of `freeProdKernel`. -/
theorem freeProdKernel_def {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g h : A ∗ B) :
    freeProdKernel RA RB hA0 hB0 g h =
      ‖freeProdHilbertMap RA RB hA0 hB0 g - freeProdHilbertMap RA RB hA0 hB0 h‖ ^ 2 := by rfl

/-- `freeProdKernel` vanishes on the diagonal. -/
@[simp, grind =]
theorem freeProdKernel_self {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) :
    freeProdKernel RA RB hA0 hB0 g g = 0 := by
  simp [freeProdKernel_def]

/-- Symmetry of `freeProdKernel`. -/
theorem freeProdKernel_symm {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g h : A ∗ B) :
    freeProdKernel RA RB hA0 hB0 g h = freeProdKernel RA RB hA0 hB0 h g := by
  rw [freeProdKernel_def, freeProdKernel_def, norm_sub_rev]

/-- Nonnegativity of `freeProdKernel`. -/
theorem freeProdKernel_nonneg {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g h : A ∗ B) :
    0 ≤ freeProdKernel RA RB hA0 hB0 g h := by
  rw [freeProdKernel_def]; positivity

private noncomputable def starCosetDistSq {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB] (RA : A → HA) (RB : B → HB)
    (x y : (⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B)) :
    StarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B) → ℝ
  | ⟨false, q⟩ =>
      ‖RA (cosetSyllable x ⟨false, q⟩) -
        RA (cosetSyllable y ⟨false, q⟩)‖ ^ 2
  | ⟨true, q⟩ =>
      ‖RB (cosetSyllable x ⟨true, q⟩) -
        RB (cosetSyllable y ⟨true, q⟩)‖ ^ 2

private lemma freeProdKernel_eq_tsum_starCosetDistSq {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g h : A ∗ B) :
    freeProdKernel RA RB hA0 hB0 g h =
      ∑' s : StarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B),
        starCosetDistSq RA RB (coprodEquivBotGraphProduct A B g)
          (coprodEquivBotGraphProduct A B h) s := by
  let u := freeProdHilbertMap RA RB hA0 hB0 g - freeProdHilbertMap RA RB hA0 hB0 h
  have hrpow := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  rw [(by norm_num : (2 : ℝ≥0∞).toReal = 2), Real.rpow_two] at hrpow
  rw [freeProdKernel_def, hrpow, ← (bassSerreCosetEquivStarCoset A B).tsum_eq]
  refine tsum_congr fun t ↦ ?_
  rw [Real.rpow_two]
  cases t with
  | inl q =>
      simp only [u, lp.coeFn_sub, Pi.sub_apply, freeProdHilbertMap_apply_inl]
      rfl
  | inr q =>
      simp only [u, lp.coeFn_sub, Pi.sub_apply, freeProdHilbertMap_apply_inr]
      rfl

private lemma tsum_starCosetDistSq_of_mul {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    {RA : A → HA} {RB : B → HB}
    (hRA_inv : ∀ a x y : A, ‖RA (a * x) - RA (a * y)‖ ^ 2 = ‖RA x - RA y‖ ^ 2)
    (hRB_inv : ∀ b x y : B, ‖RB (b * x) - RB (b * y)‖ ^ 2 = ‖RB x - RB y‖ ^ 2)
    (v : Bool) (c : Bool.rec A B v)
    (x y : (⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B)) :
    (∑' s, starCosetDistSq RA RB
        (SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) v c * x)
        (SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) v c * y) s) =
      ∑' s, starCosetDistSq RA RB x y s := by
  let γ := SimpleGraph.GraphProduct.of (⊥ : SimpleGraph Bool) (Bool.rec A B) v c
  rw [← (MulAction.toPerm γ⁻¹).tsum_eq (starCosetDistSq RA RB x y)]
  refine tsum_congr fun s ↦ ?_
  classical
  by_cases hs : s = baseStarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B) v
  · subst hs
    have hfix : γ⁻¹ • baseStarCoset (⊥ : SimpleGraph Bool)
        (Bool.rec A B) v =
        baseStarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B) v := by
      dsimp only [γ]; rw [← map_inv]
      exact of_smul_baseStarCoset v c⁻¹
    simp only [MulAction.toPerm_apply, hfix]
    cases v with
    | false =>
        dsimp only at c
        have hx := cosetSyllable_of_mul_baseStarCoset
          (Γ := (⊥ : SimpleGraph Bool)) (G := Bool.rec A B) false c x
        have hy := cosetSyllable_of_mul_baseStarCoset
          (Γ := (⊥ : SimpleGraph Bool)) (G := Bool.rec A B) false c y
        dsimp only [starCosetDistSq, γ] at hx hy ⊢
        rw [hx, hy, hRA_inv]
    | true =>
        dsimp only at c
        have hx := cosetSyllable_of_mul_baseStarCoset
          (Γ := (⊥ : SimpleGraph Bool)) (G := Bool.rec A B) true c x
        have hy := cosetSyllable_of_mul_baseStarCoset
          (Γ := (⊥ : SimpleGraph Bool)) (G := Bool.rec A B) true c y
        dsimp only [starCosetDistSq, γ] at hx hy ⊢
        rw [hx, hy, hRB_inv]
  · have hx := cosetSyllable_of_mul_of_ne_baseStarCoset c x hs
    have hy := cosetSyllable_of_mul_of_ne_baseStarCoset c y hs
    rcases s with ⟨w, q⟩
    cases w <;>
      · simp only [MulAction.toPerm_apply]
        dsimp only [starCosetDistSq, γ] at hx hy ⊢
        rw [hx, hy]; rfl

/-- **Left-multiplication invariance of `freeProdKernel`.** When `RA` and `RB` realize
left-invariant functions `φA : A → ℝ` and `φB : B → ℝ` on the factors
(`φA (y⁻¹ * x) = ‖RA x - RA y‖ ^ 2` and `φB (y⁻¹ * x) = ‖RB x - RB y‖ ^ 2`), the kernel
`freeProdKernel RA RB hA0 hB0` on `A ∗ B` satisfies `k(f * g, f * h) = k(g, h)` for all
`f, g, h : A ∗ B`. -/
theorem freeProdKernel_mul_left {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    {φA : A → ℝ} {φB : B → ℝ} {RA : A → HA} {RB : B → HB}
    (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    (hφA : ∀ x y : A, φA (y⁻¹ * x) = ‖RA x - RA y‖ ^ 2)
    (hφB : ∀ x y : B, φB (y⁻¹ * x) = ‖RB x - RB y‖ ^ 2)
    (f g h : A ∗ B) :
    freeProdKernel RA RB hA0 hB0 (f * g) (f * h) = freeProdKernel RA RB hA0 hB0 g h := by
  have hRA_inv (a x y : A) : ‖RA (a * x) - RA (a * y)‖ ^ 2 = ‖RA x - RA y‖ ^ 2 := by
    rw [← hφA, ← hφA, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hRB_inv (b x y : B) : ‖RB (b * x) - RB (b * y)‖ ^ 2 = ‖RB x - RB y‖ ^ 2 := by
    rw [← hφB, ← hφB, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  induction f using induction_left_coprod generalizing g h with
  | one => simp
  | mul_inl a f' ih =>
      rw [mul_assoc, mul_assoc, ← ih g h, freeProdKernel_eq_tsum_starCosetDistSq,
        freeProdKernel_eq_tsum_starCosetDistSq]
      simp only [map_mul, coprodEquivBotGraphProduct_inl]
      exact tsum_starCosetDistSq_of_mul hRA_inv hRB_inv false a _ _
  | mul_inr b f' ih =>
      rw [mul_assoc, mul_assoc, ← ih g h, freeProdKernel_eq_tsum_starCosetDistSq,
        freeProdKernel_eq_tsum_starCosetDistSq]
      simp only [map_mul, coprodEquivBotGraphProduct_inr]
      exact tsum_starCosetDistSq_of_mul hRA_inv hRB_inv true b _ _

/-- Reduction of `freeProdKernel g h` to the identity-anchored form `freeProdKernel (h⁻¹ * g) 1`. -/
theorem freeProdKernel_eq_inv_mul_one {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    {φA : A → ℝ} {φB : B → ℝ} {RA : A → HA} {RB : B → HB}
    (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    (hφA : ∀ x y : A, φA (y⁻¹ * x) = ‖RA x - RA y‖ ^ 2)
    (hφB : ∀ x y : B, φB (y⁻¹ * x) = ‖RB x - RB y‖ ^ 2)
    (g h : A ∗ B) :
    freeProdKernel RA RB hA0 hB0 g h = freeProdKernel RA RB hA0 hB0 (h⁻¹ * g) 1 := by
  simpa only [inv_mul_cancel] using (freeProdKernel_mul_left hA0 hB0 hφA hφB h⁻¹ g h).symm
end LeftInvariantKernel

/-! ### Proper CND functional $\phi = l_r + \tilde{\phi}$, augmented realization, and stability -/

section ProperCNDAndStability
universe u v

/-- Conditionally negative-definite function $\tilde{\phi}(g) = k(g, 1) = \|R(g)\|^2$ induced on
`A ∗ B` by `freeProdKernel`. -/
noncomputable def freeProdTildePhi {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) : ℝ :=
  freeProdKernel RA RB hA0 hB0 g 1

/-- Definitional unfolding of `freeProdTildePhi`. -/
theorem freeProdTildePhi_def {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) :
    freeProdTildePhi RA RB hA0 hB0 g = freeProdKernel RA RB hA0 hB0 g 1 := by rfl

/-- `freeProdTildePhi` vanishes at `1 : A ∗ B`. -/
@[simp, grind =]
theorem freeProdTildePhi_one {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) :
    freeProdTildePhi RA RB hA0 hB0 1 = 0 :=
  freeProdKernel_self RA RB hA0 hB0 1

/-- Real-valued reduced normal-form syllable length $l_r(g)$ on `A ∗ B`. -/
noncomputable def freeProdReducedLength {A B : Type u} [Group A] [Group B] (g : A ∗ B) : ℝ :=
  reducedLength (coprodEquivBotGraphProduct A B g)

/-- Definitional unfolding of `freeProdReducedLength`. -/
theorem freeProdReducedLength_def {A B : Type u} [Group A] [Group B] (g : A ∗ B) :
    freeProdReducedLength g =
      reducedLength (coprodEquivBotGraphProduct A B g) := by rfl

/-- `freeProdReducedLength` vanishes at `1 : A ∗ B`. -/
@[simp, grind =]
theorem freeProdReducedLength_one {A B : Type u} [Group A] [Group B] :
    freeProdReducedLength (1 : A ∗ B) = 0 := by
  simp [freeProdReducedLength_def]

/-- Combined functional $\phi(g) = l_r(g) + \tilde{\phi}(g)$ on `A ∗ B`. -/
noncomputable def freeProdPhi {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) : ℝ :=
  freeProdReducedLength g + freeProdTildePhi RA RB hA0 hB0 g

/-- Definitional unfolding of `freeProdPhi`. -/
theorem freeProdPhi_def {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) :
    freeProdPhi RA RB hA0 hB0 g = freeProdReducedLength g + freeProdTildePhi RA RB hA0 hB0 g := by
  rfl

/-- `freeProdPhi` vanishes at `1 : A ∗ B`. -/
@[simp, grind =]
theorem freeProdPhi_one {A B : Type u} [Group A] [Group B] {HA HB : Type v}
    [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) :
    freeProdPhi RA RB hA0 hB0 1 = 0 := by
  simp [freeProdPhi_def]

private def syllablePhi {A B : Type u} [Group A] [Group B] (φA : A → ℝ) (φB : B → ℝ) :
    SimpleGraph.GraphProduct.Syllable (Bool.rec A B) → ℝ
  | ⟨false, a, _⟩ => φA a
  | ⟨true, b, _⟩ => φB b

private lemma starCosetDistSq_eval_syllable {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    {φA : A → ℝ} {φB : B → ℝ} {RA : A → HA} {RB : B → HB}
    (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    (hRA : HaagerupProperty.IsHaagerupRealization φA RA)
    (hRB : HaagerupProperty.IsHaagerupRealization φB RB)
    (s : SimpleGraph.GraphProduct.Syllable (Bool.rec A B))
    (q : (⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B) ⧸
      starSubgroup (⊥ : SimpleGraph Bool) (Bool.rec A B) s.1)
    (x : (⊥ : SimpleGraph Bool).GraphProduct (Bool.rec A B))
    (hcos : cosetSyllable x ⟨s.1, q⟩ = s.2.1) :
    starCosetDistSq RA RB x 1 ⟨s.1, q⟩ = syllablePhi φA φB s := by
  rcases s with ⟨v, a, ha⟩
  cases v with
  | false =>
      dsimp only [starCosetDistSq, syllablePhi] at hcos ⊢
      rw [hcos, cosetSyllable_one, hA0, sub_zero, ← hRA.eq_norm_sq]
  | true =>
      dsimp only [starCosetDistSq, syllablePhi] at hcos ⊢
      rw [hcos, cosetSyllable_one, hB0, sub_zero, ← hRB.eq_norm_sq]

private lemma freeProdTildePhi_evalWord_of_isReducedWord {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    {φA : A → ℝ} {φB : B → ℝ} {RA : A → HA} {RB : B → HB}
    (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    (hRA : HaagerupProperty.IsHaagerupRealization φA RA)
    (hRB : HaagerupProperty.IsHaagerupRealization φB RB)
    {W : List (SimpleGraph.GraphProduct.Syllable (Bool.rec A B))}
    (hW : SimpleGraph.GraphProduct.IsReducedWord (⊥ : SimpleGraph Bool) W) {g : A ∗ B}
    (hg : coprodEquivBotGraphProduct A B g = SimpleGraph.GraphProduct.evalWord ⊥ W) :
    freeProdTildePhi RA RB hA0 hB0 g = ∑ i : Fin W.length, syllablePhi φA φB (W[i]) := by
  classical
  rw [freeProdTildePhi_def, freeProdKernel_eq_tsum_starCosetDistSq, hg, map_one]
  let S : Finset (StarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B)) :=
    Finset.univ.image (wordStarCoset (⊥ : SimpleGraph Bool) W)
  rw [tsum_eq_sum (s := S) fun s hs ↦ ?_]
  · rw [Finset.sum_image fun i _ j _ hij ↦
      wordStarCoset_injective_of_isReducedWord hW hij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact starCosetDistSq_eval_syllable hA0 hB0 hRA hRB (W[i])
      (wordStarCoset (⊥ : SimpleGraph Bool) W i).2
      (SimpleGraph.GraphProduct.evalWord ⊥ W)
      (cosetSyllable_evalWord_wordStarCoset_of_isReducedWord hW i)
  · have hnotMem :
        s ∉ Set.range (wordStarCoset (⊥ : SimpleGraph Bool) W) :=
      fun ⟨i, hi⟩ ↦ hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have h1 := cosetSyllable_evalWord_eq_one_of_notMem_range hnotMem
    rcases s with ⟨v, q⟩
    cases v <;>
      · dsimp only [starCosetDistSq]
        rw [h1, cosetSyllable_one, sub_self, norm_zero, sq, mul_zero]

/-- **Proper symmetric conditional negative definiteness of `freeProdPhi`.** When `(φA, RA)` and
`(φB, RB)` are Hilbert squared-distance realizations on `A` and `B`, the functional
`freeProdPhi RA RB hA0 hB0 = l_r + freeProdTildePhi` is proper, symmetric, and conditionally
negative definite on `A ∗ B`. -/
theorem isProperSymmetricCND_freeProdPhi {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    {φA : A → ℝ} {φB : B → ℝ} {RA : A → HA} {RB : B → HB}
    (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    (hRA : HaagerupProperty.IsHaagerupRealization φA RA)
    (hRB : HaagerupProperty.IsHaagerupRealization φB RB) :
    HaagerupProperty.IsProperSymmetricCND (freeProdPhi RA RB hA0 hB0) := by
  obtain ⟨_, hRA_dist, hRA_lim⟩ := HaagerupProperty.isHaagerupRealization_iff.mp hRA
  obtain ⟨_, hRB_dist, hRB_lim⟩ := HaagerupProperty.isHaagerupRealization_iff.mp hRB
  refine HaagerupProperty.isProperSymmetricCND_iff.mpr
    ⟨?_, fun g ↦ ?_, tendsto_atTop.mpr fun M ↦ eventually_cofinite.mpr ?_⟩
  · have hcnd_lr :
        TauCeti.IsConditionallyNegDef (fun g h : A ∗ B ↦ freeProdReducedLength (h⁻¹ * g)) :=
      (isConditionallyNegDef_reducedLength_inv_mul
        (Γ := (⊥ : SimpleGraph Bool)) (G := Bool.rec A B)).comp
        (coprodEquivBotGraphProduct A B) |>.congr fun g h ↦ by
          simp [freeProdReducedLength_def, map_mul, map_inv]
    have hcnd_tilde :
        TauCeti.IsConditionallyNegDef
          (fun g h : A ∗ B ↦ freeProdTildePhi RA RB hA0 hB0 (h⁻¹ * g)) := by
      refine (TauCeti.isConditionallyNegDef_norm_sub_sq.comp
        (freeProdHilbertMap RA RB hA0 hB0)).congr fun g h ↦ ?_
      rw [← freeProdKernel_def, freeProdKernel_eq_inv_mul_one hA0 hB0 hRA_dist hRB_dist,
        freeProdTildePhi_def]
    exact hcnd_lr.add hcnd_tilde
  · simp only [freeProdPhi_def, freeProdReducedLength_def, map_inv,
      reducedLength_inv, freeProdTildePhi_def]
    congr 1
    have hinv := freeProdKernel_mul_left hA0 hB0 hRA_dist hRB_dist g g⁻¹ 1
    rw [mul_inv_cancel, mul_one, freeProdKernel_symm] at hinv
    exact hinv.symm
  · classical
    let K : ℕ := Nat.ceil (max M 0)
    have hSA : {a : A | ¬ (M ≤ φA a)}.Finite :=
      eventually_cofinite.mp (tendsto_atTop.mp hRA_lim M)
    have hSB : {b : B | ¬ (M ≤ φB b)}.Finite :=
      eventually_cofinite.mp (tendsto_atTop.mp hRB_lim M)
    let T : Set (SimpleGraph.GraphProduct.Syllable (Bool.rec A B)) :=
      {s | syllablePhi φA φB s < M}
    have hT : T.Finite := by
      let fA : {a : A // a ≠ 1} → SimpleGraph.GraphProduct.Syllable (Bool.rec A B) :=
        fun a ↦ ⟨false, a⟩
      let fB : {b : B // b ≠ 1} → SimpleGraph.GraphProduct.Syllable (Bool.rec A B) :=
        fun b ↦ ⟨true, b⟩
      have hA_sub : {a : {a : A // a ≠ 1} | a.1 ∈ {x : A | ¬ (M ≤ φA x)}}.Finite :=
        hSA.preimage Subtype.val_injective.injOn
      have hB_sub : {b : {b : B // b ≠ 1} | b.1 ∈ {y : B | ¬ (M ≤ φB y)}}.Finite :=
        hSB.preimage Subtype.val_injective.injOn
      refine ((hA_sub.image fA).union (hB_sub.image fB)).subset ?_
      rintro ⟨v, a, ha⟩ hs
      cases v with
      | false => exact Or.inl ⟨⟨a, ha⟩, not_le.mpr hs, rfl⟩
      | true => exact Or.inr ⟨⟨a, ha⟩, not_le.mpr hs, rfl⟩
    let _ : Finite T := hT.to_subtype
    have hlists :
        {W : List (SimpleGraph.GraphProduct.Syllable (Bool.rec A B)) |
          W.length ≤ K ∧ ∀ s ∈ W, s ∈ T}.Finite := by
      refine ((List.finite_length_le T K).image (List.map Subtype.val)).subset ?_
      rintro W ⟨hlen, hmem⟩
      exact ⟨W.attachWith (· ∈ T) hmem, by simpa using hlen, List.attachWith_map_subtype_val hmem⟩
    let evalSymm : List (SimpleGraph.GraphProduct.Syllable (Bool.rec A B)) → A ∗ B :=
      fun W ↦ (coprodEquivBotGraphProduct A B).symm (SimpleGraph.GraphProduct.evalWord ⊥ W)
    refine (hlists.image evalSymm).subset fun g hg ↦ ?_
    rw [Set.mem_ofPred_eq, not_le] at hg
    obtain ⟨W, hW, heval⟩ := SimpleGraph.GraphProduct.exists_isReducedWord_evalWord_eq
      (Γ := (⊥ : SimpleGraph Bool)) (coprodEquivBotGraphProduct A B g)
    have htilde := freeProdTildePhi_evalWord_of_isReducedWord hA0 hB0 hRA hRB hW heval.symm
    have htilde_nonneg : 0 ≤ freeProdTildePhi RA RB hA0 hB0 g :=
      freeProdKernel_nonneg _ _ _ _ _ _
    have hlr_eq : freeProdReducedLength g = (W.length : ℝ) := by
      rw [freeProdReducedLength_def, ← heval,
        reducedLength_evalWord_of_isReducedWord hW]
    have hlen_le : W.length ≤ K := by
      have hW_lt : (W.length : ℝ) < M := by
        rw [freeProdPhi_def, hlr_eq] at hg; linarith
      have hW_le_K : (W.length : ℝ) ≤ (K : ℝ) :=
        (hW_lt.le.trans (le_max_left M 0)).trans (Nat.le_ceil _)
      exact_mod_cast hW_le_K
    have hsyl_nonneg (j : Fin W.length) : 0 ≤ syllablePhi φA φB (W[j]) := by
      rcases W[j] with ⟨v, x, _⟩
      cases v with
      | false => exact hRA.nonneg x
      | true => exact hRB.nonneg x
    refine ⟨W, ⟨hlen_le, fun s hs ↦ ?_⟩, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      let idx : Fin W.length := ⟨i, hi⟩
      change syllablePhi φA φB (W[idx]) < M
      have hsingle : syllablePhi φA φB (W[idx]) ≤
          ∑ j : Fin W.length, syllablePhi φA φB (W[j]) :=
        Finset.single_le_sum (fun j _ ↦ hsyl_nonneg j) (Finset.mem_univ idx)
      have hlr_nonneg : 0 ≤ freeProdReducedLength g := by rw [hlr_eq]; positivity
      rw [freeProdPhi_def, htilde] at hg
      linarith
    · simp only [evalSymm, heval, MulEquiv.symm_apply_apply]

/-- **Counterexample to unaugmented Hilbert realization on `ℤ * ℤ`.**
On the finitely generated infinite group `Multiplicative ℤ` with the standard squared-distance
realization `RZ g = (Multiplicative.toAdd g : ℝ)` of `φZ g = (Multiplicative.toAdd g : ℝ) ^ 2` in
`ℝ`, the unaugmented map `freeProdHilbertMap RZ RZ h0 h0` fails
`HaagerupProperty.IsHaagerupRealization` for `freeProdPhi`: at `inl (ofAdd 1)`, `freeProdPhi`
evaluates to `2` whereas `‖R(g) - R(1)‖ ^ 2` evaluates to `1`. -/
theorem freeProd_unaugmented_not_isHaagerupRealization_int :
    let φZ : Multiplicative ℤ → ℝ := fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) ^ 2
    let RZ : Multiplicative ℤ → ℝ := fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ)
    Group.FG (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      HaagerupProperty.IsHaagerupRealization φZ RZ ∧
      ¬ HaagerupProperty.IsHaagerupRealization
          (freeProdPhi RZ RZ (by simp [RZ]) (by simp [RZ]))
          (freeProdHilbertMap RZ RZ (by simp [RZ]) (by simp [RZ])) := by
  refine ⟨AddGroup.fg_iff_mul_fg.mp inferInstance,
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective,
    HaagerupProperty.isHaagerupRealization_multiplicative_int, fun hReal ↦ ?_⟩
  obtain ⟨_, hdist, _⟩ := HaagerupProperty.isHaagerupRealization_iff.mp hReal
  let g₀ : (Multiplicative ℤ) ∗ (Multiplicative ℤ) := Monoid.Coprod.inl (Multiplicative.ofAdd 1)
  have heq := hdist g₀ 1
  rw [inv_one, one_mul, ← freeProdKernel_def, ← freeProdTildePhi_def, freeProdPhi_def] at heq
  have hne1 : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by decide
  have hlr : freeProdReducedLength g₀ = 1 := by
    rw [freeProdReducedLength_def]
    dsimp only [g₀]
    rw [coprodEquivBotGraphProduct_inl]
    exact reducedLength_of_ne_one hne1
  linarith

/-- Augmented Hilbert space $\ell^2(\mathcal{W} \times \mathrm{Bool}; \mathbb{R}) \oplus_2
\bigoplus_{t \in T} \mathcal{H}_t$ combining Reckwerdt's wallspace $\ell^2$-space with the
Bass–Serre Hilbert direct sum. -/
abbrev FreeProdAugmentedHilbertSpace (A B : Type u) [Group A] [Group B] (HA HB : Type v)
    [NormedAddCommGroup HA] [NormedAddCommGroup HB] : Type (max u v) :=
  WithLp 2
    (lp (fun _ : (Σ t : StarCoset (⊥ : SimpleGraph Bool) (Bool.rec A B),
        Bool.rec A B t.1) × Bool ↦ ℝ) 2 ×
      FreeProdHilbertSpace A B HA HB)

/-- Augmented Hilbert map $(g \mapsto (\tfrac{1}{2} \Phi_W(g), R(g)))$ whose squared distances
realize $\phi(h^{-1} g) = l_r(h^{-1} g) + \tilde{\phi}(h^{-1} g)$ on `A ∗ B`. -/
noncomputable def freeProdAugmentedHilbertMap {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [NormedAddCommGroup HB]
    (RA : A → HA) (RB : B → HB) (hA0 : RA 1 = 0) (hB0 : RB 1 = 0) (g : A ∗ B) :
    FreeProdAugmentedHilbertSpace A B HA HB :=
  WithLp.toLp 2
    ((1 / 2 : ℝ) • Wallspace.wallFeatureVec
        (isWallspace_reckwerdtWallspace
          (Γ := (⊥ : SimpleGraph Bool)) (G := Bool.rec A B))
        1 (coprodEquivBotGraphProduct A B g),
      freeProdHilbertMap RA RB hA0 hB0 g)

/-- **Augmented Hilbert squared-distance realization of `freeProdPhi`.** Taking the $\ell^2$
orthogonal sum of `(1 / 2)` times Reckwerdt's wallspace feature vector with `freeProdHilbertMap`
yields a genuine `HaagerupProperty.IsHaagerupRealization` of `freeProdPhi` on `A ∗ B`. -/
theorem isHaagerupRealization_freeProdPhi_augmented {A B : Type u} [Group A] [Group B]
    {HA HB : Type v} [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    {φA : A → ℝ} {φB : B → ℝ} {RA : A → HA} {RB : B → HB}
    (hA0 : RA 1 = 0) (hB0 : RB 1 = 0)
    (hRA : HaagerupProperty.IsHaagerupRealization φA RA)
    (hRB : HaagerupProperty.IsHaagerupRealization φB RB) :
    HaagerupProperty.IsHaagerupRealization
      (freeProdPhi RA RB hA0 hB0)
      (freeProdAugmentedHilbertMap RA RB hA0 hB0) := by
  obtain ⟨_, hRA_dist, _⟩ := HaagerupProperty.isHaagerupRealization_iff.mp hRA
  obtain ⟨_, hRB_dist, _⟩ := HaagerupProperty.isHaagerupRealization_iff.mp hRB
  have hcnd :=
    HaagerupProperty.isProperSymmetricCND_iff.mp (isProperSymmetricCND_freeProdPhi hA0 hB0 hRA hRB)
  refine HaagerupProperty.isHaagerupRealization_iff.mpr ⟨?_, fun g h ↦ ?_, hcnd.2.2⟩
  · simp [freeProdAugmentedHilbertMap]
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [freeProdAugmentedHilbertMap, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hwall := Wallspace.norm_sub_wallFeatureVec_sq_eq_of_not_betwixtsPoint
      (isWallspace_reckwerdtWallspace
        (Γ := (⊥ : SimpleGraph Bool)) (G := Bool.rec A B))
      1 (coprodEquivBotGraphProduct A B g) (coprodEquivBotGraphProduct A B h)
      (fun ω ↦
        (isGenuinePartition_reckwerdtWallspace ω).not_betwixtsPoint _)
      (fun ω ↦
        (isGenuinePartition_reckwerdtWallspace ω).not_betwixtsPoint _)
    rw [hwall, wallSeparationCount_reckwerdtWallspace_real,
      reducedDist_def, ← map_inv, ← map_mul, ← freeProdReducedLength_def,
      ← freeProdKernel_def, freeProdKernel_eq_inv_mul_one hA0 hB0 hRA_dist hRB_dist,
      ← freeProdTildePhi_def, freeProdPhi_def]
    ring

private lemma hasHaagerupProperty_countable_same_univ {A B : Type u} [Group A] [Group B]
    [Countable A] [Countable B]
    (hA : TauCeti.HasHaagerupProperty A) (hB : TauCeti.HasHaagerupProperty B) :
    TauCeti.HasHaagerupProperty (A ∗ B) := by
  obtain ⟨HA, _, _, _, φA, RA, hRA⟩ :=
    HaagerupProperty.hasHaagerupProperty_iff_exists_isHaagerupRealization.mp hA
  obtain ⟨HB, _, _, _, φB, RB, hRB⟩ :=
    HaagerupProperty.hasHaagerupProperty_iff_exists_isHaagerupRealization.mp hB
  have hA0 : RA 1 = 0 := (HaagerupProperty.isHaagerupRealization_iff.mp hRA).1
  have hB0 : RB 1 = 0 := (HaagerupProperty.isHaagerupRealization_iff.mp hRB).1
  have hCND : HaagerupProperty.HasProperSymmetricCND (A ∗ B) :=
    HaagerupProperty.hasProperSymmetricCND_iff.mpr
      ⟨freeProdPhi RA RB hA0 hB0, isProperSymmetricCND_freeProdPhi hA0 hB0 hRA hRB⟩
  exact hCND.hasHaagerupProperty

private lemma map_injective_of_injective {A₁ B₁ A₂ B₂ : Type u}
    [Group A₁] [Group B₁] [Group A₂] [Group B₂]
    {fA : A₁ →* A₂} {fB : B₁ →* B₂}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    Function.Injective (Monoid.Coprod.map fA fB) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  obtain ⟨W, hW, heval⟩ := SimpleGraph.GraphProduct.exists_isReducedWord_evalWord_eq
    (Γ := (⊥ : SimpleGraph Bool)) (coprodEquivBotGraphProduct A₁ B₁ x)
  let mapSyl : SimpleGraph.GraphProduct.Syllable (Bool.rec A₁ B₁) →
      SimpleGraph.GraphProduct.Syllable (Bool.rec A₂ B₂)
    | ⟨false, a, ha⟩ => ⟨false, fA a, fun h1 ↦ ha (hfA (h1.trans fA.map_one.symm))⟩
    | ⟨true, b, hb⟩ => ⟨true, fB b, fun h1 ↦ hb (hfB (h1.trans fB.map_one.symm))⟩
  have hfst (s : SimpleGraph.GraphProduct.Syllable (Bool.rec A₁ B₁)) : (mapSyl s).1 = s.1 := by
    rcases s with ⟨v, _, _⟩; cases v <;> rfl
  have hW' : SimpleGraph.GraphProduct.IsReducedWord (⊥ : SimpleGraph Bool) (W.map mapSyl) := by
    rw [SimpleGraph.GraphProduct.isReducedWord_bot_iff] at hW ⊢
    rw [List.isChain_map]
    exact hW.imp fun s t hne ↦ by rwa [hfst, hfst]
  have heval_map : ∀ U : List (SimpleGraph.GraphProduct.Syllable (Bool.rec A₁ B₁)),
      coprodEquivBotGraphProduct A₂ B₂
        (Monoid.Coprod.map fA fB ((coprodEquivBotGraphProduct A₁ B₁).symm
          (SimpleGraph.GraphProduct.evalWord ⊥ U))) =
        SimpleGraph.GraphProduct.evalWord ⊥ (U.map mapSyl) := by
    intro U
    induction U with
    | nil => simp
    | cons s U ih =>
        rw [List.map_cons, SimpleGraph.GraphProduct.evalWord_cons,
          SimpleGraph.GraphProduct.evalWord_cons, map_mul, map_mul, map_mul, ← ih]
        congr 1
        rcases s with ⟨v, a, ha⟩
        cases v with
        | false =>
            change coprodEquivBotGraphProduct A₂ B₂
                (Monoid.Coprod.map fA fB ((coprodEquivBotGraphProduct A₁ B₁).symm
                  (SimpleGraph.GraphProduct.of ⊥ _ false a))) =
              SimpleGraph.GraphProduct.of ⊥ _ false (fA a)
            rw [coprodEquivBotGraphProduct_symm_of_false, Monoid.Coprod.map_apply_inl,
              coprodEquivBotGraphProduct_inl]
        | true =>
            change coprodEquivBotGraphProduct A₂ B₂
                (Monoid.Coprod.map fA fB ((coprodEquivBotGraphProduct A₁ B₁).symm
                  (SimpleGraph.GraphProduct.of ⊥ _ true a))) =
              SimpleGraph.GraphProduct.of ⊥ _ true (fB a)
            rw [coprodEquivBotGraphProduct_symm_of_true, Monoid.Coprod.map_apply_inr,
              coprodEquivBotGraphProduct_inr]
  have hx_symm : (coprodEquivBotGraphProduct A₁ B₁).symm
      (SimpleGraph.GraphProduct.evalWord ⊥ W) = x := by
    rw [heval, MulEquiv.symm_apply_apply]
  have hmap_eval := heval_map W
  rw [hx_symm, hx, map_one] at hmap_eval
  have hlen : ((W.map mapSyl).length : ℝ) = 0 := by
    rw [← reducedLength_evalWord_of_isReducedWord hW', ← hmap_eval,
      reducedLength_one]
  simp only [List.length_map, Nat.cast_eq_zero, List.length_eq_zero_iff] at hlen
  rw [← hx_symm, hlen]
  simp

private lemma exists_finset_mem_map_range {A B : Type u} [Group A] [Group B] (g : A ∗ B) :
    ∃ (FA : Finset A) (FB : Finset B),
      g ∈ (Monoid.Coprod.map (Subgroup.closure (FA : Set A)).subtype
        (Subgroup.closure (FB : Set B)).subtype).range := by
  classical
  induction g using induction_left_coprod with
  | one => exact ⟨∅, ∅, 1, map_one _⟩
  | mul_inl a y ih =>
      obtain ⟨FA, FB, z, rfl⟩ := ih
      let FA' : Finset A := insert a FA
      have hleA : Subgroup.closure (FA : Set A) ≤ Subgroup.closure (FA' : Set A) :=
        Subgroup.closure_mono (by simp [FA'])
      let j := Monoid.Coprod.map (Subgroup.inclusion hleA)
        (MonoidHom.id (Subgroup.closure (FB : Set B)))
      refine ⟨FA', FB, Monoid.Coprod.inl ⟨a, Subgroup.subset_closure (by simp [FA'])⟩ * j z, ?_⟩
      have hcomp : (Monoid.Coprod.map (Subgroup.closure (FA' : Set A)).subtype
          (Subgroup.closure (FB : Set B)).subtype).comp j =
          Monoid.Coprod.map (Subgroup.closure (FA : Set A)).subtype
            (Subgroup.closure (FB : Set B)).subtype :=
        Monoid.Coprod.hom_ext rfl rfl
      rw [map_mul, Monoid.Coprod.map_apply_inl]
      exact congrArg (Monoid.Coprod.inl a * ·) (DFunLike.congr_fun hcomp z)
  | mul_inr b y ih =>
      obtain ⟨FA, FB, z, rfl⟩ := ih
      let FB' : Finset B := insert b FB
      have hleB : Subgroup.closure (FB : Set B) ≤ Subgroup.closure (FB' : Set B) :=
        Subgroup.closure_mono (by simp [FB'])
      let j := Monoid.Coprod.map (MonoidHom.id (Subgroup.closure (FA : Set A)))
        (Subgroup.inclusion hleB)
      refine ⟨FA, FB', Monoid.Coprod.inr ⟨b, Subgroup.subset_closure (by simp [FB'])⟩ * j z, ?_⟩
      have hcomp : (Monoid.Coprod.map (Subgroup.closure (FA : Set A)).subtype
          (Subgroup.closure (FB' : Set B)).subtype).comp j =
          Monoid.Coprod.map (Subgroup.closure (FA : Set A)).subtype
            (Subgroup.closure (FB : Set B)).subtype :=
        Monoid.Coprod.hom_ext rfl rfl
      rw [map_mul, Monoid.Coprod.map_apply_inr]
      exact congrArg (Monoid.Coprod.inr b * ·) (DFunLike.congr_fun hcomp z)

private lemma countable_closure_finset {G : Type*} [Group G] (F : Finset G) :
    Countable (Subgroup.closure (F : Set G)) := by
  let K : Subgroup G := Subgroup.closure (F : Set G)
  let A : Set K := {x : K | (x : G) ∈ F}
  have hAFin : A.Finite := F.finite_toSet.preimage K.subtype_injective.injOn
  have hmem : ∀ g (hg : g ∈ K), (⟨g, hg⟩ : K) ∈ Subgroup.closure A := fun g hg ↦
    Subgroup.closure_induction
      (fun x hx ↦ Subgroup.subset_closure hx)
      (one_mem _)
      (fun _ _ _ _ ihx ihy ↦ mul_mem ihx ihy)
      (fun _ _ ihx ↦ inv_mem ihx) hg
  have hA_top : Subgroup.closure A = ⊤ := eq_top_iff.mpr fun ⟨g, hg⟩ _ ↦ hmem g hg
  exact HaagerupProperty.countable_of_closure_eq_top_of_finite hA_top hAFin

private lemma hasHaagerupProperty_same_univ {A B : Type u} [Group A] [Group B]
    (hA : TauCeti.HasHaagerupProperty A) (hB : TauCeti.HasHaagerupProperty B) :
    TauCeti.HasHaagerupProperty (A ∗ B) := by
  classical
  refine HaagerupProperty.hasHaagerupProperty_iff_forall_fg_subgroup.mpr fun K hK ↦ ?_
  obtain ⟨S, rfl, hSFin⟩ := (Subgroup.fg_iff K).mp hK
  let F : Finset (A ∗ B) := hSFin.toFinset
  choose fFA fFB hf_mem using exists_finset_mem_map_range (A := A) (B := B)
  let FA : Finset A := F.biUnion fFA
  let FB : Finset B := F.biUnion fFB
  let KA : Subgroup A := Subgroup.closure (FA : Set A)
  let KB : Subgroup B := Subgroup.closure (FB : Set B)
  let _ : Countable KA := countable_closure_finset FA
  let _ : Countable KB := countable_closure_finset FB
  have hKAKB : TauCeti.HasHaagerupProperty (KA ∗ KB) :=
    hasHaagerupProperty_countable_same_univ (hA.subgroup KA) (hB.subgroup KB)
  let ι : KA ∗ KB →* A ∗ B := Monoid.Coprod.map KA.subtype KB.subtype
  have hι_inj : Function.Injective ι :=
    map_injective_of_injective KA.subtype_injective KB.subtype_injective
  have hS_le : Subgroup.closure S ≤ ι.range := by
    rw [Subgroup.closure_le]
    intro g hg
    have hgF : g ∈ F := hSFin.mem_toFinset.mpr hg
    obtain ⟨z, hz⟩ := hf_mem g
    have hleA : Subgroup.closure (fFA g : Set A) ≤ KA :=
      Subgroup.closure_mono (Finset.subset_biUnion_of_mem fFA hgF)
    have hleB : Subgroup.closure (fFB g : Set B) ≤ KB :=
      Subgroup.closure_mono (Finset.subset_biUnion_of_mem fFB hgF)
    let j := Monoid.Coprod.map (Subgroup.inclusion hleA) (Subgroup.inclusion hleB)
    refine ⟨j z, ?_⟩
    have hcomp : ι.comp j = Monoid.Coprod.map (Subgroup.closure (fFA g : Set A)).subtype
        (Subgroup.closure (fFB g : Set B)).subtype :=
      Monoid.Coprod.hom_ext rfl rfl
    exact (DFunLike.congr_fun hcomp z).trans hz
  let eRange : (KA ∗ KB) ≃* ι.range :=
    MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun x y h ↦ hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have hRange : TauCeti.HasHaagerupProperty ι.range :=
    hKAKB.of_injective eRange.symm.toMonoidHom eRange.symm.injective
  exact hRange.of_injective (Subgroup.inclusion hS_le) (Subgroup.inclusion_injective hS_le)

/-- **Stability of the Haagerup property under binary free products.** For any two discrete groups
`A` and `B` with the Haagerup property, their free product `A ∗ B` has the Haagerup property. -/
theorem freeProd_hasHaagerupProperty {A : Type u} {B : Type v} [Group A] [Group B]
    (hA : TauCeti.HasHaagerupProperty A) (hB : TauCeti.HasHaagerupProperty B) :
    TauCeti.HasHaagerupProperty (A ∗ B) := by
  let eA : ULift.{v} A ≃* A := MulEquiv.ulift
  let eB : ULift.{u} B ≃* B := MulEquiv.ulift
  have hA' : TauCeti.HasHaagerupProperty (ULift.{v} A) :=
    hA.of_injective eA.toMonoidHom eA.injective
  have hB' : TauCeti.HasHaagerupProperty (ULift.{u} B) :=
    hB.of_injective eB.toMonoidHom eB.injective
  have hU := hasHaagerupProperty_same_univ hA' hB'
  let e : (A ∗ B) ≃* ((ULift.{v} A) ∗ (ULift.{u} B)) :=
    MulEquiv.coprodCongr eA.symm eB.symm
  exact hU.of_injective e.toMonoidHom e.injective
end ProperCNDAndStability

end Papers.arxiv_2602_03568
