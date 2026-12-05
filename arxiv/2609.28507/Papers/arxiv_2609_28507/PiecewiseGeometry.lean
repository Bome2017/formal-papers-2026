module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congyi Luo, "A proof of the
   Athanasiadis-Chapoton ordinal-sum conjecture", arXiv:2609.28507v1,
   https://arxiv.org/abs/2609.28507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28507.OrdinalSumOrder
public import Papers.arxiv_2609_28507.OrdinalSumShear

/-!
# Ehrhart Monoids, Non-Affine Equivalence, and Piecewise Unimodular Opposite Geometry

This module formalizes the Ehrhart-monoid and non-additivity remarks in Section 4.1, the minimal
non-affinely-equivalent example in Section 4.3, and the opposite-preorder piecewise-unimodular and
mutation geometry problem in Section 5.1 of Congyi Luo, *A proof of the Athanasiadis–Chapoton
ordinal-sum conjecture* (`arXiv:2609.28507v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_28507.ehrhartSubmonoid`,
  `Papers.arxiv_2609_28507.polarPreorderEhrhartSubmonoid`: the Ehrhart monoid
  $S_P = \{(z, m) \in \mathbb{Z}^E \times \mathbb{N} : z \in m P \cap \mathbb{Z}^E\}$ of a convex
  set $P \ni 0$, with degree fibers equal to `LatticePolytope.latticeSet P m`.
- `Papers.arxiv_2609_28507.ordinalShear_unit_pos`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_neg`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_not_add`,
  `Papers.arxiv_2609_28507.ordinalShearIntEquiv_unit_not_add`: singleton counterexample showing
  that the shear $\Phi$ does not preserve vector addition.
- `Papers.arxiv_2609_28507.polarPreorderPolytope_twoChain_eq_quadrilateral`,
  `Papers.arxiv_2609_28507.freeSum_polarPreorderPolytope_unit_eq_diamond`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_of_nonpos`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_of_nonneg`: explicit vertex and piecewise-linear
  descriptions for the two-element chain `Unit ⊕ₗ Unit` versus the diamond free sum.
- `Papers.arxiv_2609_28507.ehrCount_polarPreorderPolytope_twoChain`,
  `Papers.arxiv_2609_28507.twoChain_binomial_formula`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_twoChain`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_twoChain`,
  `Papers.arxiv_2609_28507.not_exists_affineEquiv_freeSum_twoChain`: exact enumerative formulas
  $L_P(m) = \binom{m+2}{2} + 2\binom{m+1}{2} + \binom{m}{2} = 2m^2 + 2m + 1$,
  $h^*(P; X) = (1 + X)^2$, $\mathrm{Vol}_{\mathbb{Z}}(P) = 4$, and proof that no affine equivalence
  maps the diamond free sum onto the two-chain polar preorder polytope.
- `Papers.arxiv_2609_28507.HasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.IsUnimodularLinearOrMutationStep`,
  `Papers.arxiv_2609_28507.HasMutationOppositeMap`,
  `Papers.arxiv_2609_28507.exists_latticeDilationEquiv_of_hasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.polarPreorderOppositeConjectureFor_of_hasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.hasMutationOppositeMap_of_selfDual`,
  `Papers.arxiv_2609_28507.hasMutationOppositeMap_fin_two`: formulation of Problem 5.2, proof that
  an affirmative piecewise-unimodular answer yields lattice-point bijections at all real scales and
  implies the Athanasiadis–Chapoton opposite-preorder conjecture, and unconditional self-dual and
  `Fin 2` witnesses.

## Source correspondence

- `sections/ehrhart.tex` (`arXiv:2609.28507v1`, lines 63–71):
  `Papers.arxiv_2609_28507.ehrhartSubmonoid`, `Papers.arxiv_2609_28507.mem_ehrhartSubmonoid`,
  `Papers.arxiv_2609_28507.ehrhartSubmonoid_fiber_eq_latticeSet`,
  `Papers.arxiv_2609_28507.polarPreorderEhrhartSubmonoid`,
  `Papers.arxiv_2609_28507.polarPreorderEhrhartSubmonoid_def`,
  `Papers.arxiv_2609_28507.mem_polarPreorderEhrhartSubmonoid`,
  `Papers.arxiv_2609_28507.polarPreorderEhrhartSubmonoid_fiber_eq_latticeSet`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_pos`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_neg`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_not_add`,
  `Papers.arxiv_2609_28507.ordinalShearIntEquiv_unit_not_add`
- `sections/consequences.tex` (`arXiv:2609.28507v1`, lines 30–51):
  `Papers.arxiv_2609_28507.polarPreorderPolytope_twoChain_eq_quadrilateral`,
  `Papers.arxiv_2609_28507.freeSum_polarPreorderPolytope_unit_eq_diamond`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_of_nonpos`,
  `Papers.arxiv_2609_28507.ordinalShear_unit_of_nonneg`,
  `Papers.arxiv_2609_28507.ehrCount_polarPreorderPolytope_twoChain`,
  `Papers.arxiv_2609_28507.twoChain_binomial_formula`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_twoChain`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_twoChain`,
  `Papers.arxiv_2609_28507.not_exists_affineEquiv_freeSum_twoChain`
- `sections/discussion.tex` (`arXiv:2609.28507v1`,
  `\label{dualgeometry}`, lines 33–42): `Papers.arxiv_2609_28507.HasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.hasPiecewiseUnimodularOppositeMap_def`,
  `Papers.arxiv_2609_28507.hasPiecewiseUnimodularOppositeMap_iff`,
  `Papers.arxiv_2609_28507.IsUnimodularLinearOrMutationStep`,
  `Papers.arxiv_2609_28507.isUnimodularLinearOrMutationStep_def`,
  `Papers.arxiv_2609_28507.isUnimodularLinearOrMutationStep_iff`,
  `Papers.arxiv_2609_28507.HasMutationOppositeMap`,
  `Papers.arxiv_2609_28507.hasMutationOppositeMap_def`,
  `Papers.arxiv_2609_28507.hasMutationOppositeMap_iff`,
  `Papers.arxiv_2609_28507.HasMutationOppositeMap.hasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.exists_latticeDilationEquiv_of_hasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.ehrCount_eq_of_hasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.polarPreorderOppositeConjectureFor_of_hasPiecewiseUnimodularOppositeMap`,
  `Papers.arxiv_2609_28507.hasMutationOppositeMap_of_selfDual`,
  `Papers.arxiv_2609_28507.hasPiecewiseUnimodularOppositeMap_of_selfDual`,
  `Papers.arxiv_2609_28507.hasMutationOppositeMap_fin_two`,
  `Papers.arxiv_2609_28507.hasPiecewiseUnimodularOppositeMap_fin_two`
-/

@[expose] public section

open scoped Pointwise Polynomial

namespace Papers.arxiv_2609_28507

open Order LatticePolytope

/-! ### Ehrhart monoids and non-additivity of the ordinal-sum shear -/

section EhrhartSubmonoid

/-- The Ehrhart additive submonoid $S_P = \{(z, m) \in \mathbb{Z}^E \times \mathbb{N} :
z \in m P \cap \mathbb{Z}^E\}$ associated with a convex set $P \subseteq \mathbb{R}^E$ containing
the origin. -/
def ehrhartSubmonoid {E : Type*} (P : Set (E → ℝ)) (hP0 : (0 : E → ℝ) ∈ P)
    (hPconv : Convex ℝ P) : AddSubmonoid ((E → ℤ) × ℕ) where
  carrier := {zm | intCast zm.1 ∈ (zm.2 : ℝ) • P}
  zero_mem' := by
    change intCast 0 ∈ ((0 : ℕ) : ℝ) • P
    rw [intCast_zero, Nat.cast_zero]
    exact ⟨0, hP0, zero_smul ℝ 0⟩
  add_mem' := by
    rintro ⟨z₁, m₁⟩ ⟨z₂, m₂⟩ hz₁ hz₂
    change intCast (z₁ + z₂) ∈ ((m₁ + m₂ : ℕ) : ℝ) • P
    have hcast : intCast (z₁ + z₂) = intCast z₁ + intCast z₂ := by
      funext i; simp [intCast_apply]
    rw [hcast, Nat.cast_add, hPconv.add_smul (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂)]
    exact Set.add_mem_add hz₁ hz₂

@[simp, grind =] lemma mem_ehrhartSubmonoid {E : Type*} {P : Set (E → ℝ)}
    {hP0 : (0 : E → ℝ) ∈ P} {hPconv : Convex ℝ P} {zm : (E → ℤ) × ℕ} :
    zm ∈ ehrhartSubmonoid P hP0 hPconv ↔ intCast zm.1 ∈ (zm.2 : ℝ) • P := Iff.rfl

/-- The degree-$m$ fiber of `LatticePolytope.ehrhartSubmonoid P hP0 hPconv` coincides with
`LatticePolytope.latticeSet P m`. -/
theorem ehrhartSubmonoid_fiber_eq_latticeSet {E : Type*} (P : Set (E → ℝ))
    (hP0 : (0 : E → ℝ) ∈ P) (hPconv : Convex ℝ P) (m : ℕ) :
    {z : E → ℤ | (z, m) ∈ ehrhartSubmonoid P hP0 hPconv} = latticeSet P m := by
  ext z; rw [Set.mem_ofPred_eq, mem_ehrhartSubmonoid, mem_latticeSet, intCast_def]

end EhrhartSubmonoid

section EhrhartMonoidAndNonAdditivity

/-- The Ehrhart additive submonoid $S_{\mathcal{R}_\tau^\vee} \le \mathbb{Z}^E \times \mathbb{N}$ of
`Order.polarPreorderPolytope E` for a finite preorder $E$. -/
noncomputable def polarPreorderEhrhartSubmonoid (E : Type*) [Preorder E] [Finite E] :
    AddSubmonoid ((E → ℤ) × ℕ) :=
  ehrhartSubmonoid (polarPreorderPolytope E) (zero_mem_polarPreorderPolytope E)
    (convex_polarPreorderPolytope E)

/-- Definitional characterization of `Papers.arxiv_2609_28507.polarPreorderEhrhartSubmonoid`. -/
theorem polarPreorderEhrhartSubmonoid_def (E : Type*) [Preorder E] [Finite E] :
    polarPreorderEhrhartSubmonoid E =
      ehrhartSubmonoid (polarPreorderPolytope E) (zero_mem_polarPreorderPolytope E)
        (convex_polarPreorderPolytope E) := rfl

@[simp, grind =] lemma mem_polarPreorderEhrhartSubmonoid {E : Type*} [Preorder E] [Finite E]
    {zm : (E → ℤ) × ℕ} :
    zm ∈ polarPreorderEhrhartSubmonoid E ↔
      LatticePolytope.intCast zm.1 ∈ (zm.2 : ℝ) • polarPreorderPolytope E := Iff.rfl

/-- The degree-$m$ fiber of `Papers.arxiv_2609_28507.polarPreorderEhrhartSubmonoid E` equals
`LatticePolytope.latticeSet (polarPreorderPolytope E) m`. -/
theorem polarPreorderEhrhartSubmonoid_fiber_eq_latticeSet (E : Type*) [Preorder E] [Finite E]
    (m : ℕ) :
    {z : E → ℤ | (z, m) ∈ polarPreorderEhrhartSubmonoid E} =
      LatticePolytope.latticeSet (polarPreorderPolytope E) m :=
  ehrhartSubmonoid_fiber_eq_latticeSet _ _ _ m

/-- On singleton factors `Unit`, `Order.ordinalShear Unit Unit` maps $(0, 1)$ to $(1, 1)$. -/
theorem ordinalShear_unit_pos :
    ordinalShear Unit Unit (ordinalPair 0 1) = ordinalPair 1 1 := by
  have hnorm : ‖posPart (1 : Unit → ℝ)‖ = 1 := by simp [norm_posPart_eq_sup']
  rw [ordinalShear_ordinalPair, hnorm, zero_add]; rfl

/-- On singleton factors `Unit`, `Order.ordinalShear Unit Unit` fixes $(0, -1)$. -/
theorem ordinalShear_unit_neg :
    ordinalShear Unit Unit (ordinalPair 0 (-1)) = ordinalPair 0 (-1) := by
  have hnorm : ‖posPart (-1 : Unit → ℝ)‖ = 0 := by simp [norm_posPart_eq_sup']
  rw [ordinalShear_ordinalPair, hnorm]
  funext u; rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp

/-- Non-additivity of `Order.ordinalShear` on singleton factors:
$\Phi((0, 1) + (0, -1)) \ne \Phi(0, 1) + \Phi(0, -1)$. -/
theorem ordinalShear_unit_not_add :
    ordinalShear Unit Unit (ordinalPair 0 1 + ordinalPair 0 (-1)) ≠
      ordinalShear Unit Unit (ordinalPair 0 1) + ordinalShear Unit Unit (ordinalPair 0 (-1)) := by
  intro h
  have hsum0 : (ordinalPair (0 : Unit → ℝ) (1 : Unit → ℝ) +
      ordinalPair (0 : Unit → ℝ) (-1 : Unit → ℝ)) = ordinalPair 0 0 := by
    rw [← ordinalPair_add, add_zero, add_neg_cancel]
  have h0 : ordinalShear Unit Unit (ordinalPair 0 0) = ordinalPair 0 0 := by
    rw [ordinalShear_ordinalPair, posPart_zero, norm_zero]
    funext u; rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp
  rw [hsum0, h0, ordinalShear_unit_pos, ordinalShear_unit_neg, ← ordinalPair_add] at h
  have hinl := congrFun h (Sum.inlₗ ())
  norm_num at hinl

/-- Integer-lattice non-additivity of `Order.ordinalShearIntEquiv Unit Unit` at $(0, 1)$ and
$(0, -1)$. -/
theorem ordinalShearIntEquiv_unit_not_add :
    ordinalShearIntEquiv Unit Unit (ordinalPair 0 1 + ordinalPair 0 (-1)) ≠
      ordinalShearIntEquiv Unit Unit (ordinalPair 0 1) +
        ordinalShearIntEquiv Unit Unit (ordinalPair 0 (-1)) := by
  intro h
  have hcast := congrArg LatticePolytope.intCast h
  have hadd : ∀ u v : (Unit ⊕ₗ Unit) → ℤ,
      LatticePolytope.intCast (u + v) = LatticePolytope.intCast u + LatticePolytope.intCast v :=
    fun u v ↦ funext fun s ↦ by simp [LatticePolytope.intCast_apply]
  have hp1 : LatticePolytope.intCast (ordinalPair (0 : Unit → ℤ) (1 : Unit → ℤ)) =
      ordinalPair (0 : Unit → ℝ) (1 : Unit → ℝ) := by
    funext s; rcases toLex.surjective s with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp [LatticePolytope.intCast_apply]
  have hn1 : LatticePolytope.intCast (ordinalPair (0 : Unit → ℤ) (-1 : Unit → ℤ)) =
      ordinalPair (0 : Unit → ℝ) (-1 : Unit → ℝ) := by
    funext s; rcases toLex.surjective s with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp [LatticePolytope.intCast_apply]
  rw [intCast_ordinalShearIntEquiv, hadd, hadd, intCast_ordinalShearIntEquiv,
    intCast_ordinalShearIntEquiv, hp1, hn1] at hcast
  exact ordinalShear_unit_not_add hcast

end EhrhartMonoidAndNonAdditivity

/-! ### The smallest example without affine equivalence (`Unit ⊕ₗ Unit`) -/

section TwoChainExample

/-- Explicit quadrilateral vertex description of the polar preorder polytope of the two-element
chain `Unit ⊕ₗ Unit`:
$\mathcal{R}_{\mathrm{Unit} \oplus \mathrm{Unit}}^\vee =
\mathrm{conv}\{(-1, 0), (0, -1), (1, 0), (1, 1)\}$. -/
theorem polarPreorderPolytope_twoChain_eq_quadrilateral :
    polarPreorderPolytope (Unit ⊕ₗ Unit) =
      convexHull ℝ {ordinalPair (-1) 0, ordinalPair 0 (-1), ordinalPair 1 0, ordinalPair 1 1} := by
  rw [polarPreorderPolytope_of_nonempty]
  congr 1; ext v
  simp only [mem_polarPreorderGenerators, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨s, rfl⟩ | ⟨I, ⟨t, ht⟩, rfl⟩)
    · rcases toLex.surjective s with ⟨⟨⟩ | ⟨⟩, rfl⟩
      · refine Or.inl (funext fun u ↦ ?_)
        rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩
        · simp
        · simp [negBasisVec_apply_of_ne (show (Sum.inrₗ () : Unit ⊕ₗ Unit) ≠ Sum.inlₗ () by decide)]
      · refine Or.inr (Or.inl (funext fun u ↦ ?_))
        rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩
        · simp [negBasisVec_apply_of_ne (show (Sum.inlₗ () : Unit ⊕ₗ Unit) ≠ Sum.inrₗ () by decide)]
        · simp
    · have hinl : (Sum.inlₗ () : Unit ⊕ₗ Unit) ∈ I := by
        rcases toLex.surjective t with ⟨⟨⟩ | ⟨⟩, rfl⟩
        · exact ht
        · exact I.lower (Sum.Lex.inl_le_inr () ()) ht
      by_cases hinr : (Sum.inrₗ () : Unit ⊕ₗ Unit) ∈ I
      · refine Or.inr (Or.inr (Or.inr (funext fun u ↦ ?_)))
        rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp [hinl, hinr]
      · refine Or.inr (Or.inr (Or.inl (funext fun u ↦ ?_)))
        rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp [hinl, hinr]
  · rintro (rfl | rfl | rfl | rfl)
    · refine Or.inl ⟨Sum.inlₗ (), funext fun u ↦ ?_⟩
      rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩
      · simp
      · simp [negBasisVec_apply_of_ne (show (Sum.inrₗ () : Unit ⊕ₗ Unit) ≠ Sum.inlₗ () by decide)]
    · refine Or.inl ⟨Sum.inrₗ (), funext fun u ↦ ?_⟩
      rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩
      · simp [negBasisVec_apply_of_ne (show (Sum.inlₗ () : Unit ⊕ₗ Unit) ≠ Sum.inrₗ () by decide)]
      · simp
    · let I₁ : LowerSet (Unit ⊕ₗ Unit) :=
        ⟨{Sum.inlₗ ()}, by
          intro a b hba ha
          rw [Set.mem_singleton_iff] at ha ⊢
          subst ha
          rcases toLex.surjective b with ⟨⟨⟩ | ⟨⟩, rfl⟩
          · rfl
          · exact absurd hba Sum.Lex.not_inr_le_inl⟩
      have hcoe : (I₁ : Set (Unit ⊕ₗ Unit)) = {Sum.inlₗ ()} := rfl
      refine Or.inr ⟨I₁, ⟨Sum.inlₗ (), rfl⟩, funext fun u ↦ ?_⟩
      rw [hcoe]
      rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩
      · simp
      · have hne : (Sum.inrₗ () : Unit ⊕ₗ Unit) ≠ Sum.inlₗ () := by decide
        simp [hne]
    · refine Or.inr ⟨⊤, ⟨Sum.inlₗ (), Set.mem_univ _⟩, funext fun u ↦ ?_⟩
      rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp

/-- Explicit diamond vertex description of the free sum of two singleton polar preorder polytopes:
$\mathcal{R}_{\mathrm{Unit}}^\vee \oplus \mathcal{R}_{\mathrm{Unit}}^\vee =
\mathrm{conv}\{(-1, 0), (1, 0), (0, -1), (0, 1)\}$. -/
theorem freeSum_polarPreorderPolytope_unit_eq_diamond :
    freeSum (polarPreorderPolytope Unit) (polarPreorderPolytope Unit) =
      convexHull ℝ {ordinalPair (-1) 0, ordinalPair 1 0, ordinalPair 0 (-1), ordinalPair 0 1} := by
  let S : Set ((Unit ⊕ₗ Unit) → ℝ) :=
    {ordinalPair (-1) 0, ordinalPair 1 0, ordinalPair 0 (-1), ordinalPair 0 1}
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_freeSum _ _))
  · rw [freeSum_def]
    refine convexHull_min ?_ (convex_convexHull ℝ S)
    rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [polarPreorderPolytope_of_unique Unit] at hx
      let a : ℝ := (1 - x ()) / 2; let b : ℝ := (1 + x ()) / 2
      have ha : 0 ≤ a := by dsimp only [a]; linarith [hx.2]
      have hb : 0 ≤ b := by dsimp only [b]; linarith [hx.1]
      have hab : a + b = 1 := by dsimp only [a, b]; ring
      have hmem := (convex_convexHull ℝ S)
        (subset_convexHull ℝ S (Or.inl rfl))
        (subset_convexHull ℝ S (Or.inr (Or.inl rfl))) ha hb hab
      have heq : a • ordinalPair (-1 : Unit → ℝ) (0 : Unit → ℝ) +
          b • ordinalPair (1 : Unit → ℝ) (0 : Unit → ℝ) = ordinalPair x 0 := by
        funext u; rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩
        · simp [a, b]; ring
        · simp
      rwa [← heq]
    · rw [polarPreorderPolytope_of_unique Unit] at hy
      let a : ℝ := (1 - y ()) / 2; let b : ℝ := (1 + y ()) / 2
      have ha : 0 ≤ a := by dsimp only [a]; linarith [hy.2]
      have hb : 0 ≤ b := by dsimp only [b]; linarith [hy.1]
      have hab : a + b = 1 := by dsimp only [a, b]; ring
      have hmem := (convex_convexHull ℝ S)
        (subset_convexHull ℝ S (Or.inr (Or.inr (Or.inl rfl))))
        (subset_convexHull ℝ S (Or.inr (Or.inr (Or.inr rfl)))) ha hb hab
      have heq : a • ordinalPair (0 : Unit → ℝ) (-1 : Unit → ℝ) +
          b • ordinalPair (0 : Unit → ℝ) (1 : Unit → ℝ) = ordinalPair 0 y := by
        funext u; rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩
        · simp
        · simp [a, b]; ring
      rwa [← heq]
  · rintro z (rfl | rfl | rfl | rfl)
    · exact inl_mem_freeSum (by rw [polarPreorderPolytope_of_unique]; norm_num)
    · exact inl_mem_freeSum (by rw [polarPreorderPolytope_of_unique]; norm_num)
    · exact inr_mem_freeSum (by rw [polarPreorderPolytope_of_unique]; norm_num)
    · exact inr_mem_freeSum (by rw [polarPreorderPolytope_of_unique]; norm_num)

/-- On the lower half-plane $y \le 0$, `Order.ordinalShear Unit Unit` acts as the identity. -/
theorem ordinalShear_unit_of_nonpos {x y : Unit → ℝ} (hy : y () ≤ 0) :
    ordinalShear Unit Unit (ordinalPair x y) = ordinalPair x y := by
  have hnorm : ‖posPart y‖ = 0 := by simp [norm_posPart_eq_sup', max_eq_right hy]
  rw [ordinalShear_ordinalPair, hnorm]
  funext u; rcases toLex.surjective u with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp

/-- On the upper half-plane $y \ge 0$, `Order.ordinalShear Unit Unit` acts as $(x, y) \mapsto
(x + y, y)$. -/
theorem ordinalShear_unit_of_nonneg {x y : Unit → ℝ} (hy : 0 ≤ y ()) :
    ordinalShear Unit Unit (ordinalPair x y) = ordinalPair (x + y) y := by
  have hnorm : ‖posPart y‖ = y () := by simp [norm_posPart_eq_sup', max_eq_left hy]
  rw [ordinalShear_ordinalPair, hnorm]

private lemma preorderGauge_unit_intCast (u : Unit → ℤ) :
    preorderGauge Unit (LatticePolytope.intCast u) = ((u ()).natAbs : ℝ) := by
  rw [← coe_preorderIntScale, preorderIntScale_def]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sup_singleton, Finset.sum_singleton]
  have hsup : ((@Finset.filter Unit (fun j ↦ () ≤ j) (Classical.decPred _) {()}).sup'
      ⟨(), (@Finset.mem_filter Unit (fun j ↦ () ≤ j) (Classical.decPred _) {()} ()).mpr
        ⟨Finset.mem_singleton_self (), le_rfl⟩⟩ (fun j ↦ (u j).toNat)) = (u ()).toNat := by
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨⟩ _ ↦ le_rfl) ?_
    exact Finset.le_sup' (fun j : Unit ↦ (u j).toNat)
      ((@Finset.mem_filter Unit (fun j ↦ () ≤ j) (Classical.decPred _) {()} ()).mpr
        ⟨Finset.mem_singleton_self (), le_rfl⟩)
  rw [hsup]
  have hnat : (u ()).toNat + (((u ()).toNat : ℤ) - u ()).toNat = (u ()).natAbs := by omega
  exact_mod_cast hnat

private def diamondLatticeEquiv (m : ℕ) :
    {ab : ℤ × ℤ // ab.1.natAbs + ab.2.natAbs ≤ m} ≃
      (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m) where
  toFun ab :=
    if hpar : (ab.1.1 + ab.1.2 + (m : ℤ)) % 2 = 0 then
      Sum.inl (⟨((ab.1.1 + ab.1.2 + (m : ℤ)) / 2).toNat, by have := ab.2; omega⟩,
               ⟨((ab.1.1 - ab.1.2 + (m : ℤ)) / 2).toNat, by have := ab.2; omega⟩)
    else
      Sum.inr (⟨((ab.1.1 + ab.1.2 + (m : ℤ) - 1) / 2).toNat, by have := ab.2; omega⟩,
               ⟨((ab.1.1 - ab.1.2 + (m : ℤ) - 1) / 2).toNat, by have := ab.2; omega⟩)
  invFun
    | Sum.inl (u, v) => ⟨((u.val : ℤ) + (v.val : ℤ) - (m : ℤ), (u.val : ℤ) - (v.val : ℤ)),
        by omega⟩
    | Sum.inr (u, v) => ⟨((u.val : ℤ) + (v.val : ℤ) + 1 - (m : ℤ), (u.val : ℤ) - (v.val : ℤ)),
        by omega⟩
  left_inv ab := by
    have h := ab.2
    by_cases hpar : (ab.1.1 + ab.1.2 + (m : ℤ)) % 2 = 0
    · simp only [hpar, ↓reduceDIte]
      ext <;> dsimp only <;> omega
    · simp only [hpar, ↓reduceDIte]
      ext <;> dsimp only <;> omega
  right_inv
    | Sum.inl (u, v) => by
      have hpar : (((u.val : ℤ) + (v.val : ℤ) - (m : ℤ)) + ((u.val : ℤ) - (v.val : ℤ)) +
          (m : ℤ)) % 2 = 0 := by omega
      simp only [hpar, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
    | Sum.inr (u, v) => by
      have hpar : ¬ (((u.val : ℤ) + (v.val : ℤ) + 1 - (m : ℤ)) + ((u.val : ℤ) - (v.val : ℤ)) +
          (m : ℤ)) % 2 = 0 := by omega
      simp only [hpar, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩

/-- Exact Ehrhart polynomial of the two-chain polar preorder polytope
$P = \mathcal{R}_{\mathrm{Unit} \oplus \mathrm{Unit}}^\vee$:
$L_P(m) = 2 m^2 + 2 m + 1$ for every $m \in \mathbb{N}$. -/
theorem ehrCount_polarPreorderPolytope_twoChain (m : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope (Unit ⊕ₗ Unit)) m = 2 * m ^ 2 + 2 * m + 1 := by
  have heq1 : LatticePolytope.latticeSet (polarPreorderPolytope (Unit ⊕ₗ Unit)) m ≃
      {z : (Unit ⊕ₗ Unit) → ℤ // LatticePolytope.intCast z ∈
        (m : ℝ) • freeSum (polarPreorderPolytope Unit)
          (polarPreorderPolytope Unit)} :=
    (Equiv.subtypeEquivRight fun _ ↦ LatticePolytope.mem_latticeSet).trans
      (ordinalShearLatticeDilationEquiv Unit Unit (Nat.cast_nonneg m)).symm
  have heq2 : {z : (Unit ⊕ₗ Unit) → ℤ // LatticePolytope.intCast z ∈
      (m : ℝ) • freeSum (polarPreorderPolytope Unit)
        (polarPreorderPolytope Unit)} ≃
      {ab : ℤ × ℤ // ab.1.natAbs + ab.2.natAbs ≤ m} :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨(z (Sum.inlₗ ()), z (Sum.inrₗ ())), by
        rw [smul_freeSum_polarPreorderPolytope_eq_sublevel Unit Unit (Nat.cast_nonneg m),
          Set.mem_ofPred_eq] at hz
        have hfst : fstBlock (LatticePolytope.intCast z) =
            LatticePolytope.intCast (fstBlock z) := rfl
        have hsnd : sndBlock (LatticePolytope.intCast z) =
            LatticePolytope.intCast (sndBlock z) := rfl
        rw [hfst, hsnd, preorderGauge_unit_intCast, preorderGauge_unit_intCast] at hz
        exact_mod_cast hz⟩
      invFun := fun ab ↦ ⟨ordinalPair (fun _ ↦ ab.1.1) (fun _ ↦ ab.1.2), by
        rw [smul_freeSum_polarPreorderPolytope_eq_sublevel Unit Unit (Nat.cast_nonneg m),
          Set.mem_ofPred_eq]
        have hfst : fstBlock (LatticePolytope.intCast
            (ordinalPair (fun _ : Unit ↦ ab.1.1) (fun _ : Unit ↦ ab.1.2))) =
            LatticePolytope.intCast (fun _ : Unit ↦ ab.1.1) := rfl
        have hsnd : sndBlock (LatticePolytope.intCast
            (ordinalPair (fun _ : Unit ↦ ab.1.1) (fun _ : Unit ↦ ab.1.2))) =
            LatticePolytope.intCast (fun _ : Unit ↦ ab.1.2) := rfl
        rw [hfst, hsnd, preorderGauge_unit_intCast, preorderGauge_unit_intCast]
        exact_mod_cast ab.2⟩
      left_inv := fun z ↦ Subtype.ext (funext fun s ↦ by
        rcases toLex.surjective s with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> rfl)
      right_inv := fun _ ↦ rfl }
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (heq1.trans (heq2.trans (diamondLatticeEquiv m))),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- Binomial-coefficient expansion for $L_P(m)$ on the two-element chain:
$\binom{m+2}{2} + 2\binom{m+1}{2} + \binom{m}{2} = 2m^2 + 2m + 1$ for all $m \in \mathbb{N}$. -/
theorem twoChain_binomial_formula (m : ℕ) :
    (m + 2).choose 2 + 2 * (m + 1).choose 2 + m.choose 2 = 2 * m ^ 2 + 2 * m + 1 := by
  have h2 : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := fun n ↦ by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  rcases m with _ | k
  · decide
  · have hmul : 2 * ((k + 1 + 2).choose 2 + 2 * (k + 1 + 1).choose 2 + (k + 1).choose 2) =
        2 * (2 * (k + 1) ^ 2 + 2 * (k + 1) + 1) := by
      have hk3 := h2 (k + 1 + 2); have hk2 := h2 (k + 1 + 1); have hk1 := h2 (k + 1)
      rw [show k + 1 + 2 - 1 = k + 2 by omega] at hk3
      rw [show k + 1 + 1 - 1 = k + 1 by omega] at hk2
      rw [show k + 1 - 1 = k by omega] at hk1
      calc
        2 * ((k + 1 + 2).choose 2 + 2 * (k + 1 + 1).choose 2 + (k + 1).choose 2) =
            2 * (k + 1 + 2).choose 2 + 2 * (2 * (k + 1 + 1).choose 2) + 2 * (k + 1).choose 2 := by
              ring
        _ = (k + 1 + 2) * (k + 2) + 2 * ((k + 1 + 1) * (k + 1)) + (k + 1) * k := by
              rw [hk3, hk2, hk1]
        _ = 2 * (2 * (k + 1) ^ 2 + 2 * (k + 1) + 1) := by ring
    omega

/-- Intrinsic $h^*$-polynomial of the two-chain polar preorder polytope:
$h^*(\mathcal{R}_{\mathrm{Unit} \oplus \mathrm{Unit}}^\vee; X) = (1 + X)^2$. -/
theorem hStarPoly_polarPreorderPolytope_twoChain :
    LatticePolytope.hStarPoly (polarPreorderPolytope (Unit ⊕ₗ Unit)) = (1 + Polynomial.X) ^ 2 := by
  have hdim : LatticePolytope.affineDim (polarPreorderPolytope (Unit ⊕ₗ Unit)) = 2 := by
    rw [affineDim_polarPreorderPolytope]; decide
  have hdeg : ((1 + Polynomial.X : ℝ[X]) ^ 2).natDegree ≤ 2 := by
    have h1 : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le 1 Polynomial.X).trans
        (max_le (by simp) Polynomial.natDegree_X_le)
    exact (Polynomial.natDegree_pow_le).trans (by omega)
  refine LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries hdim hdeg ?_
  have hs1 : (1 - PowerSeries.X : PowerSeries ℝ) *
      LatticePolytope.ehrhartSeries (polarPreorderPolytope (Unit ⊕ₗ Unit)) =
        PowerSeries.mk (fun k : ℕ ↦ if k = 0 then 1 else 4 * (k : ℝ)) := by
    ext k; rw [PowerSeries.coeff_mk]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
        PowerSeries.constantCoeff_X, sub_zero, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
        LatticePolytope.coeff_ehrhartSeries, ehrCount_polarPreorderPolytope_twoChain,
        ite_eq_left rfl]; norm_num
    | succ n =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries,
        ehrCount_polarPreorderPolytope_twoChain, ehrCount_polarPreorderPolytope_twoChain,
        ite_eq_right (Nat.succ_ne_zero n)]; push_cast; ring
  have hs2 : (1 - PowerSeries.X : PowerSeries ℝ) *
      PowerSeries.mk (fun k : ℕ ↦ if k = 0 then 1 else 4 * (k : ℝ)) =
        PowerSeries.mk (fun k : ℕ ↦ if k = 0 then 1 else if k = 1 then 3 else 4) := by
    ext k; rw [PowerSeries.coeff_mk]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
        PowerSeries.constantCoeff_X, sub_zero, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_mk]; norm_num
    | succ n =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
      cases n with
      | zero => norm_num
      | succ r =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show r + 2 ≠ 1 by omega]; push_cast; ring
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 *
      LatticePolytope.ehrhartSeries (polarPreorderPolytope (Unit ⊕ₗ Unit)) =
        (1 - PowerSeries.X) *
          ((1 - PowerSeries.X) *
            ((1 - PowerSeries.X) *
              LatticePolytope.ehrhartSeries (polarPreorderPolytope (Unit ⊕ₗ Unit)))) := by ring
  rw [hpow, hs1, hs2]
  have hpoly : ((1 + Polynomial.X : ℝ[X]) ^ 2) = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 := by ring
  rw [hpoly]; ext k
  rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    show (2 : ℝ[X]) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_mk]; norm_num
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    rcases m with _ | _ | r
    · norm_num
    · norm_num
    · simp [show r + 3 ≠ 2 by omega]

/-- Normalized lattice area of the two-chain polar preorder polytope:
$\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_{\mathrm{Unit} \oplus \mathrm{Unit}}^\vee) = 4$. -/
theorem normalizedVolume_polarPreorderPolytope_twoChain :
    LatticePolytope.normalizedVolume (polarPreorderPolytope (Unit ⊕ₗ Unit)) = 4 := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one,
    hStarPoly_polarPreorderPolytope_twoChain]
  simp; norm_num

private lemma mem_extremePoints_convexHull_of_strict_max {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {v₀ : V} (hv₀ : v₀ ∈ S) (φ : V →ₗ[ℝ] ℝ)
    (hmax : ∀ v ∈ S, v ≠ v₀ → φ v < φ v₀) :
    v₀ ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hcomb_lt : ∀ {c d p q : ℝ}, 0 < c → 0 < d → c + d = 1 → p ≤ φ v₀ → q ≤ φ v₀ →
      (p < φ v₀ ∨ q < φ v₀) → c * p + d * q < φ v₀ := by
    intro c d p q hc hd hcd hp hq hlt
    have hsum : c * φ v₀ + d * φ v₀ = φ v₀ := by rw [← add_mul, hcd, one_mul]
    rcases hlt with hp_lt | hq_lt
    · have h1 := mul_lt_mul_of_pos_left hp_lt hc
      have h2 := mul_le_mul_of_nonneg_left hq hd.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hp hc.le
      have h2 := mul_lt_mul_of_pos_left hq_lt hd
      linarith
  have hsub : convexHull ℝ S ⊆ {u : V | u = v₀ ∨ φ u < φ v₀} := by
    refine convexHull_min (fun v hv ↦ ?_) (fun x hx y hy a b ha hb hab ↦ ?_)
    · by_cases hvv : v = v₀
      · exact Or.inl hvv
      · exact Or.inr (hmax v hv hvv)
    · rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa
      · rcases hb.eq_or_lt with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa
        · rcases hx with rfl | hx_lt <;> rcases hy with rfl | hy_lt
          · left; rw [← add_smul, hab, one_smul]
          · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            exact hcomb_lt ha_pos hb_pos hab le_rfl hy_lt.le (Or.inr hy_lt)
          · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            exact hcomb_lt ha_pos hb_pos hab hx_lt.le le_rfl (Or.inl hx_lt)
          · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            exact hcomb_lt ha_pos hb_pos hab hx_lt.le hy_lt.le (Or.inl hx_lt)
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ S hv₀, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hseg⟩ ↦ ?_⟩
  have hφ : a * φ x₁ + b * φ x₂ = φ v₀ := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg φ hseg
  rcases hsub hx₁ with rfl | hx₁_lt <;> rcases hsub hx₂ with rfl | hx₂_lt
  · exact ⟨rfl, rfl⟩
  · exact absurd hφ (hcomb_lt ha hb hab le_rfl hx₂_lt.le (Or.inr hx₂_lt)).ne
  · exact absurd hφ (hcomb_lt ha hb hab hx₁_lt.le le_rfl (Or.inl hx₁_lt)).ne
  · exact absurd hφ (hcomb_lt ha hb hab hx₁_lt.le hx₂_lt.le (Or.inl hx₁_lt)).ne

private lemma image_extremePoints_affineEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V ≃ᵃ[ℝ] V) (s : Set V) :
    f '' s.extremePoints ℝ = (f '' s).extremePoints ℝ := by
  ext b
  obtain ⟨a, rfl⟩ := f.surjective b
  have hseg : ∀ x y : V, f '' openSegment ℝ x y = openSegment ℝ (f x) (f y) :=
    image_openSegment ℝ f.toAffineMap
  rw [f.injective.mem_set_image, mem_extremePoints, mem_extremePoints, f.injective.mem_set_image]
  refine and_congr_right fun _ ↦ ⟨fun h y₁ hy₁ y₂ hy₂ hopen ↦ ?_,
    fun h x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
  · rcases hy₁ with ⟨x₁, hx₁, rfl⟩; rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    rw [← hseg, f.injective.mem_set_image] at hopen
    rcases h x₁ hx₁ x₂ hx₂ hopen with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · have hopen' : f a ∈ openSegment ℝ (f x₁) (f x₂) := hseg x₁ x₂ ▸ ⟨a, hopen, rfl⟩
    rcases h (f x₁) ⟨x₁, hx₁, rfl⟩ (f x₂) ⟨x₂, hx₂, rfl⟩ hopen' with ⟨h1, h2⟩
    exact ⟨f.injective h1, f.injective h2⟩

/-- No affine equivalence of $\mathbb{R}^{\mathrm{Unit} \oplus \mathrm{Unit}}$ maps the free-sum
diamond $\mathcal{R}_{\mathrm{Unit}}^\vee \oplus \mathcal{R}_{\mathrm{Unit}}^\vee$ onto the
two-chain quadrilateral $\mathcal{R}_{\mathrm{Unit} \oplus \mathrm{Unit}}^\vee$. -/
theorem not_exists_affineEquiv_freeSum_twoChain :
    ¬ ∃ f : (((Unit ⊕ₗ Unit) → ℝ) ≃ᵃ[ℝ] ((Unit ⊕ₗ Unit) → ℝ)),
      f '' freeSum (polarPreorderPolytope Unit) (polarPreorderPolytope Unit) =
        polarPreorderPolytope (Unit ⊕ₗ Unit) := by
  classical
  rintro ⟨f, hf⟩
  let linForm (α β : ℝ) : ((Unit ⊕ₗ Unit) → ℝ) →ₗ[ℝ] ℝ :=
    α • LinearMap.proj (Sum.inlₗ ()) + β • LinearMap.proj (Sum.inrₗ ())
  let d₁ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair (-1) 0
  let d₂ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair 1 0
  let d₃ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair 0 (-1)
  let d₄ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair 0 1
  let q₁ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair (-1) 0
  let q₂ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair 0 (-1)
  let q₃ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair 1 0
  let q₄ : (Unit ⊕ₗ Unit) → ℝ := ordinalPair 1 1
  let Dset : Set ((Unit ⊕ₗ Unit) → ℝ) := {d₁, d₂, d₃, d₄}
  let Qset : Set ((Unit ⊕ₗ Unit) → ℝ) := {q₁, q₂, q₃, q₄}
  have hDext : (convexHull ℝ Dset).extremePoints ℝ = Dset := by
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro v (rfl | rfl | rfl | rfl)
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inl rfl) (linForm (-1) 0) ?_
      rintro u (rfl | rfl | rfl | rfl) hne <;> [exact absurd rfl hne; skip; skip; skip] <;>
        simp [linForm, d₁, d₂, d₃, d₄]
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inr (Or.inl rfl)) (linForm 1 0) ?_
      rintro u (rfl | rfl | rfl | rfl) hne <;> [skip; exact absurd rfl hne; skip; skip] <;>
        simp [linForm, d₁, d₂, d₃, d₄]
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inr (Or.inr (Or.inl rfl)))
        (linForm 0 (-1)) ?_
      rintro u (rfl | rfl | rfl | rfl) hne <;> [skip; skip; exact absurd rfl hne; skip] <;>
        simp [linForm, d₁, d₂, d₃, d₄]
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inr (Or.inr (Or.inr rfl)))
        (linForm 0 1) ?_
      rintro u (rfl | rfl | rfl | rfl) hne <;> [skip; skip; skip; exact absurd rfl hne] <;>
        simp [linForm, d₁, d₂, d₃, d₄]
  have hQext : (convexHull ℝ Qset).extremePoints ℝ = Qset := by
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro v (rfl | rfl | rfl | rfl)
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inl rfl) (linForm (-2) (-1)) ?_
      rintro u (rfl | rfl | rfl | rfl) hne
      · exact absurd rfl hne
      · simp [linForm, q₁, q₂]
      · simp [linForm, q₁, q₃]
      · simp [linForm, q₁, q₄]; norm_num
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inr (Or.inl rfl)) (linForm (-1) (-2)) ?_
      rintro u (rfl | rfl | rfl | rfl) hne <;> [skip; exact absurd rfl hne; skip; skip] <;>
        simp [linForm, q₁, q₂, q₃, q₄] <;> norm_num
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inr (Or.inr (Or.inl rfl)))
        (linForm 2 (-1)) ?_
      rintro u (rfl | rfl | rfl | rfl) hne <;> [skip; skip; exact absurd rfl hne; skip] <;>
        simp [linForm, q₁, q₂, q₃, q₄]
    · refine mem_extremePoints_convexHull_of_strict_max (Or.inr (Or.inr (Or.inr rfl)))
        (linForm 1 2) ?_
      rintro u (rfl | rfl | rfl | rfl) hne <;> [skip; skip; skip; exact absurd rfl hne] <;>
        simp [linForm, q₁, q₂, q₃, q₄] <;> norm_num
  have himg_ext : f '' Dset = Qset := by
    have h1 := image_extremePoints_affineEquiv f
      (freeSum (polarPreorderPolytope Unit) (polarPreorderPolytope Unit))
    rw [hf, freeSum_polarPreorderPolytope_unit_eq_diamond,
      polarPreorderPolytope_twoChain_eq_quadrilateral] at h1
    change f '' (convexHull ℝ Dset).extremePoints ℝ = (convexHull ℝ Qset).extremePoints ℝ at h1
    rwa [hDext, hQext] at h1
  let Dfin : Finset ((Unit ⊕ₗ Unit) → ℝ) := {d₁, d₂, d₃, d₄}
  let Qfin : Finset ((Unit ⊕ₗ Unit) → ℝ) := {q₁, q₂, q₃, q₄}
  have hfin_eq : Dfin.image f = Qfin := by
    apply Finset.coe_injective
    simpa only [Dfin, Qfin, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] using
      himg_ext
  have hd_ne : d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₁ ≠ d₄ ∧ d₂ ≠ d₃ ∧ d₂ ≠ d₄ ∧ d₃ ≠ d₄ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrFun h (Sum.inlₗ ()); simp [d₁, d₂] at this; norm_num at this
    · have := congrFun h (Sum.inlₗ ()); simp [d₁, d₃] at this
    · have := congrFun h (Sum.inlₗ ()); simp [d₁, d₄] at this
    · have := congrFun h (Sum.inlₗ ()); simp [d₂, d₃] at this
    · have := congrFun h (Sum.inlₗ ()); simp [d₂, d₄] at this
    · have := congrFun h (Sum.inrₗ ()); simp [d₃, d₄] at this; norm_num at this
  have hq_ne : q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₁ ≠ q₄ ∧ q₂ ≠ q₃ ∧ q₂ ≠ q₄ ∧ q₃ ≠ q₄ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrFun h (Sum.inlₗ ()); simp [q₁, q₂] at this
    · have := congrFun h (Sum.inlₗ ()); simp [q₁, q₃] at this; norm_num at this
    · have := congrFun h (Sum.inlₗ ()); simp [q₁, q₄] at this; norm_num at this
    · have := congrFun h (Sum.inlₗ ()); simp [q₂, q₃] at this
    · have := congrFun h (Sum.inlₗ ()); simp [q₂, q₄] at this
    · have := congrFun h (Sum.inrₗ ()); simp [q₃, q₄] at this
  have hsum_eq : ∑ v ∈ Dfin, f v = ∑ q ∈ Qfin, q := by
    rw [← hfin_eq, Finset.sum_image fun _ _ _ _ h ↦ f.injective h]
  have hsumD : ∑ v ∈ Dfin, f v = f d₁ + f d₂ + f d₃ + f d₄ := by
    rcases hd_ne with ⟨h12, h13, h14, h23, h24, h34⟩
    simp only [Dfin, Finset.sum_insert (by simp [h12, h13, h14] : d₁ ∉ ({d₂, d₃, d₄} : Finset _)),
      Finset.sum_insert (by simp [h23, h24] : d₂ ∉ ({d₃, d₄} : Finset _)),
      Finset.sum_pair h34]
    abel
  have hsumQ_inl : (∑ q ∈ Qfin, q) (Sum.inlₗ ()) = 1 := by
    rcases hq_ne with ⟨h12, h13, h14, h23, h24, h34⟩
    simp only [Qfin, Finset.sum_insert (by simp [h12, h13, h14] : q₁ ∉ ({q₂, q₃, q₄} : Finset _)),
      Finset.sum_insert (by simp [h23, h24] : q₂ ∉ ({q₃, q₄} : Finset _)),
      Finset.sum_pair h34, Pi.add_apply, q₁, q₂, q₃, q₄, ordinalPair_inlₗ, Pi.neg_apply,
      Pi.zero_apply, Pi.one_apply]
    norm_num
  let L := f.toAffineMap.linear
  have hdecomp : ∀ u : (Unit ⊕ₗ Unit) → ℝ, f u = L u + f 0 := fun u ↦ by
    simpa only [AffineEquiv.coe_toAffineMap, vadd_eq_add, add_zero] using f.toAffineMap.map_vadd 0 u
  have hd12 : d₁ + d₂ = 0 := by
    funext s; rcases toLex.surjective s with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp [d₁, d₂]
  have hd34 : d₃ + d₄ = 0 := by
    funext s; rcases toLex.surjective s with ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp [d₃, d₄]
  have hpair_eq : f d₃ + f d₄ = f d₁ + f d₂ := by
    calc
      f d₃ + f d₄ = L (d₃ + d₄) + (f 0 + f 0) := by
        rw [hdecomp d₃, hdecomp d₄, map_add]; abel
      _ = L (d₁ + d₂) + (f 0 + f 0) := by rw [hd34, hd12]
      _ = f d₁ + f d₂ := by rw [hdecomp d₁, hdecomp d₂, map_add]; abel
  have hpair_inl : f d₃ (Sum.inlₗ ()) + f d₄ (Sum.inlₗ ()) =
      f d₁ (Sum.inlₗ ()) + f d₂ (Sum.inlₗ ()) := congrFun hpair_eq (Sum.inlₗ ())
  have h2_inl : 2 * (f d₁ (Sum.inlₗ ()) + f d₂ (Sum.inlₗ ())) = 1 := by
    have h := congrFun (hsumD.symm.trans hsum_eq) (Sum.inlₗ ())
    rw [hsumQ_inl] at h
    simp only [Pi.add_apply] at h
    linarith
  have hfd1 : f d₁ ∈ Qset := himg_ext ▸ ⟨d₁, Or.inl rfl, rfl⟩
  have hfd2 : f d₂ ∈ Qset := himg_ext ▸ ⟨d₂, Or.inr (Or.inl rfl), rfl⟩
  rcases hfd1 with h1 | h1 | h1 | h1 <;> rcases hfd2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at h2_inl <;> simp [q₁, q₂, q₃, q₄] at h2_inl <;> norm_num at h2_inl

end TwoChainExample

/-! ### Piecewise unimodular and mutation bijections for opposite preorders -/

section OppositeGeometryProblem

/-- Existence of a positively homogeneous piecewise unimodular homeomorphism
$T : \mathbb{R}^E \simeq_t \mathbb{R}^E$ mapping $\mathcal{R}_\tau^\vee$ onto
$\mathcal{R}_{\tau^{\mathrm{op}}}^\vee$. -/
def HasPiecewiseUnimodularOppositeMap (E : Type*) [Preorder E] [Fintype E] : Prop :=
  ∃ T : (E → ℝ) ≃ₜ (E → ℝ),
    (∀ {c : ℝ}, 0 ≤ c → ∀ z : E → ℝ, T (c • z) = c • T z) ∧
      IsPiecewiseUnimodular T ∧
      T '' polarPreorderPolytope E = polarPreorderPolytope Eᵒᵈ

/-- Definitional characterization of `Papers.arxiv_2609_28507.HasPiecewiseUnimodularOppositeMap`. -/
theorem hasPiecewiseUnimodularOppositeMap_def (E : Type*) [Preorder E] [Fintype E] :
    HasPiecewiseUnimodularOppositeMap E =
      ∃ T : (E → ℝ) ≃ₜ (E → ℝ),
        (∀ {c : ℝ}, 0 ≤ c → ∀ z : E → ℝ, T (c • z) = c • T z) ∧
          IsPiecewiseUnimodular T ∧
          T '' polarPreorderPolytope E = polarPreorderPolytope Eᵒᵈ := rfl

@[simp, grind =] lemma hasPiecewiseUnimodularOppositeMap_iff {E : Type*} [Preorder E] [Fintype E] :
    HasPiecewiseUnimodularOppositeMap E ↔
      ∃ T : (E → ℝ) ≃ₜ (E → ℝ),
        (∀ {c : ℝ}, 0 ≤ c → ∀ z : E → ℝ, T (c • z) = c • T z) ∧
          IsPiecewiseUnimodular T ∧
          T '' polarPreorderPolytope E = polarPreorderPolytope Eᵒᵈ := Iff.rfl

/-- An elementary piecewise-unimodular or dual-mutation step on $\mathbb{R}^E$: either a unimodular
integer linear map or a dual combinatorial mutation $\varphi_{w, F}$ with primitive weight $w$ and
nonempty lattice polytope $F \subseteq w^\perp$. -/
def IsUnimodularLinearOrMutationStep {E : Type*} [Fintype E] (S : (E → ℝ) → (E → ℝ)) : Prop :=
  (∃ M : Matrix E E ℤ, (let _ := Classical.decEq E; IsUnit M.det) ∧
    ∀ z : E → ℝ, S z = fun i ↦ ∑ j : E, (M i j : ℝ) * z j) ∨
  (∃ (w : E → ℤ) (T : Finset (E → ℤ)),
    IsPrimitiveIntVec w ∧ T.Nonempty ∧
      (∀ v ∈ LatticePolytope.latticePolytope T,
        ∑ i : E, LatticePolytope.intCast w i * v i = 0) ∧
      S = dualMutationMap w (LatticePolytope.latticePolytope T))

/-- Definitional characterization of `Order.IsUnimodularLinearOrMutationStep`. -/
theorem isUnimodularLinearOrMutationStep_def {E : Type*} [Fintype E] (S : (E → ℝ) → (E → ℝ)) :
    IsUnimodularLinearOrMutationStep S =
      ((∃ M : Matrix E E ℤ, (let _ := Classical.decEq E; IsUnit M.det) ∧
          ∀ z : E → ℝ, S z = fun i ↦ ∑ j : E, (M i j : ℝ) * z j) ∨
        (∃ (w : E → ℤ) (T : Finset (E → ℤ)),
          IsPrimitiveIntVec w ∧ T.Nonempty ∧
            (∀ v ∈ LatticePolytope.latticePolytope T,
              ∑ i : E, LatticePolytope.intCast w i * v i = 0) ∧
            S = dualMutationMap w (LatticePolytope.latticePolytope T))) := rfl

@[simp, grind =] lemma isUnimodularLinearOrMutationStep_iff {E : Type*} [Fintype E]
    {S : (E → ℝ) → (E → ℝ)} :
    IsUnimodularLinearOrMutationStep S ↔
      (∃ M : Matrix E E ℤ, (let _ := Classical.decEq E; IsUnit M.det) ∧
        ∀ z : E → ℝ, S z = fun i ↦ ∑ j : E, (M i j : ℝ) * z j) ∨
      (∃ (w : E → ℤ) (T : Finset (E → ℤ)),
        IsPrimitiveIntVec w ∧ T.Nonempty ∧
          (∀ v ∈ LatticePolytope.latticePolytope T,
            ∑ i : E, LatticePolytope.intCast w i * v i = 0) ∧
          S = dualMutationMap w (LatticePolytope.latticePolytope T)) := Iff.rfl

/-- Existence of a positively homogeneous piecewise unimodular homeomorphism $T$ mapping
$\mathcal{R}_\tau^\vee$ onto $\mathcal{R}_{\tau^{\mathrm{op}}}^\vee$ factored into $k$ unimodular
linear or dual-mutation steps whose intermediate polytope images $P_0, \dots, P_k$ are all
convex. -/
def HasMutationOppositeMap (E : Type*) [Preorder E] [Fintype E] : Prop :=
  ∃ (T : (E → ℝ) ≃ₜ (E → ℝ)) (k : ℕ) (S : Fin k → (E → ℝ) → (E → ℝ))
      (P : Fin (k + 1) → Set (E → ℝ)),
    (∀ {c : ℝ}, 0 ≤ c → ∀ z : E → ℝ, T (c • z) = c • T z) ∧
      IsPiecewiseUnimodular T ∧
      T '' polarPreorderPolytope E = polarPreorderPolytope Eᵒᵈ ∧
      (∀ r : Fin k, IsUnimodularLinearOrMutationStep (S r)) ∧
      P 0 = polarPreorderPolytope E ∧
      (∀ r : Fin k, P r.succ = S r '' P r.castSucc) ∧
      (∀ r : Fin (k + 1), Convex ℝ (P r)) ∧
      Fin.foldl k (fun acc r ↦ S r ∘ acc) id = ⇑T

/-- Definitional characterization of `Papers.arxiv_2609_28507.HasMutationOppositeMap`. -/
theorem hasMutationOppositeMap_def (E : Type*) [Preorder E] [Fintype E] :
    HasMutationOppositeMap E =
      ∃ (T : (E → ℝ) ≃ₜ (E → ℝ)) (k : ℕ) (S : Fin k → (E → ℝ) → (E → ℝ))
          (P : Fin (k + 1) → Set (E → ℝ)),
        (∀ {c : ℝ}, 0 ≤ c → ∀ z : E → ℝ, T (c • z) = c • T z) ∧
          IsPiecewiseUnimodular T ∧
          T '' polarPreorderPolytope E = polarPreorderPolytope Eᵒᵈ ∧
          (∀ r : Fin k, IsUnimodularLinearOrMutationStep (S r)) ∧
          P 0 = polarPreorderPolytope E ∧
          (∀ r : Fin k, P r.succ = S r '' P r.castSucc) ∧
          (∀ r : Fin (k + 1), Convex ℝ (P r)) ∧
          Fin.foldl k (fun acc r ↦ S r ∘ acc) id = ⇑T := rfl

@[simp, grind =] lemma hasMutationOppositeMap_iff {E : Type*} [Preorder E] [Fintype E] :
    HasMutationOppositeMap E ↔
      ∃ (T : (E → ℝ) ≃ₜ (E → ℝ)) (k : ℕ) (S : Fin k → (E → ℝ) → (E → ℝ))
          (P : Fin (k + 1) → Set (E → ℝ)),
        (∀ {c : ℝ}, 0 ≤ c → ∀ z : E → ℝ, T (c • z) = c • T z) ∧
          IsPiecewiseUnimodular T ∧
          T '' polarPreorderPolytope E = polarPreorderPolytope Eᵒᵈ ∧
          (∀ r : Fin k, IsUnimodularLinearOrMutationStep (S r)) ∧
          P 0 = polarPreorderPolytope E ∧
          (∀ r : Fin k, P r.succ = S r '' P r.castSucc) ∧
          (∀ r : Fin (k + 1), Convex ℝ (P r)) ∧
          Fin.foldl k (fun acc r ↦ S r ∘ acc) id = ⇑T := Iff.rfl

/-- An affirmative answer to the mutation question implies an affirmative answer to the piecewise
unimodular homeomorphism question. -/
theorem HasMutationOppositeMap.hasPiecewiseUnimodularOppositeMap {E : Type*} [Preorder E]
    [Fintype E] (h : HasMutationOppositeMap E) : HasPiecewiseUnimodularOppositeMap E := by
  rcases h with ⟨T, _, _, _, hhom, hpu, himg, _⟩
  exact ⟨T, hhom, hpu, himg⟩

/-- If `Order.HasPiecewiseUnimodularOppositeMap E` holds, then at every real scale $m \ge 0$ there
is a lattice-point bijection between $m \mathcal{R}_\tau^\vee \cap \mathbb{Z}^E$ and
$m \mathcal{R}_{\tau^{\mathrm{op}}}^\vee \cap \mathbb{Z}^{E^{\mathrm{op}}}$. -/
theorem exists_latticeDilationEquiv_of_hasPiecewiseUnimodularOppositeMap {E : Type*} [Preorder E]
    [Fintype E] (h : HasPiecewiseUnimodularOppositeMap E) {m : ℝ} (hm : 0 ≤ m) :
    Nonempty ({z : E → ℤ // LatticePolytope.intCast z ∈ m • polarPreorderPolytope E} ≃
      {w : Eᵒᵈ → ℤ // LatticePolytope.intCast w ∈ m • polarPreorderPolytope Eᵒᵈ}) := by
  rcases h with ⟨T, hhom, hpu, himg⟩
  have hex := existsUnique_intCast_of_isPiecewiseUnimodular_bijective hpu T.bijective
  let eZ : (E → ℤ) ≃ (E → ℤ) := intEquivOfPiecewiseUnimodular hpu T.bijective
  have heZ : ∀ z : E → ℤ, T (LatticePolytope.intCast z) = LatticePolytope.intCast (eZ z) :=
    fun z ↦ (hex.1 z).exists.choose_spec
  have hsmul_img : T '' (m • polarPreorderPolytope E) = m • polarPreorderPolytope Eᵒᵈ := by
    rw [← himg]
    ext y; simp only [Set.mem_image, Set.mem_smul_set]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, (hhom hm x).symm⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨m • x, ⟨x, hx, rfl⟩, hhom hm x⟩⟩
  refine ⟨{
    toFun := fun z ↦ ⟨eZ z.1, by
      change LatticePolytope.intCast (eZ z.1) ∈ m • polarPreorderPolytope Eᵒᵈ
      rw [← heZ z.1, ← hsmul_img]
      exact ⟨LatticePolytope.intCast z.1, z.2, rfl⟩⟩
    invFun := fun ⟨w, hw⟩ ↦
      let wE : E → ℤ := w
      ⟨eZ.symm wE, by
        have hw' : LatticePolytope.intCast (eZ (eZ.symm wE)) ∈
            T '' (m • polarPreorderPolytope E) := by
          rw [eZ.apply_symm_apply, hsmul_img]
          exact hw
        rw [← heZ] at hw'
        exact (T.injective.mem_set_image).mp hw'⟩
    left_inv := fun z ↦ Subtype.ext (eZ.symm_apply_apply z.1)
    right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (eZ.apply_symm_apply w) }⟩

/-- Any preorder satisfying `Order.HasPiecewiseUnimodularOppositeMap` has equal Ehrhart counts on
$\mathcal{R}_\tau^\vee$ and $\mathcal{R}_{\tau^{\mathrm{op}}}^\vee$ at every nonnegative integer
dilation $q$. -/
theorem ehrCount_eq_of_hasPiecewiseUnimodularOppositeMap {E : Type*} [Preorder E] [Fintype E]
    (h : HasPiecewiseUnimodularOppositeMap E) (q : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope E) q =
      LatticePolytope.ehrCount (polarPreorderPolytope Eᵒᵈ) q := by
  obtain ⟨eD⟩ := exists_latticeDilationEquiv_of_hasPiecewiseUnimodularOppositeMap h
    (Nat.cast_nonneg q)
  have heq : LatticePolytope.latticeSet (polarPreorderPolytope E) q ≃
      LatticePolytope.latticeSet (polarPreorderPolytope Eᵒᵈ) q :=
    (Equiv.subtypeEquivRight fun _ ↦ LatticePolytope.mem_latticeSet).trans
      (eD.trans (Equiv.subtypeEquivRight fun _ ↦ LatticePolytope.mem_latticeSet.symm))
  rw [LatticePolytope.ehrCount_def, LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq, Nat.card_congr heq]

/-- Existence of a positively homogeneous piecewise unimodular homeomorphism sending
$\mathcal{R}_\tau^\vee$ onto $\mathcal{R}_{\tau^{\mathrm{op}}}^\vee$ implies equality of their
$h^*$-polynomials (`Order.PolarPreorderOppositeConjectureFor E`). -/
theorem polarPreorderOppositeConjectureFor_of_hasPiecewiseUnimodularOppositeMap {E : Type*}
    [Preorder E] [Fintype E] (h : HasPiecewiseUnimodularOppositeMap E) :
    PolarPreorderOppositeConjectureFor E := by
  have hehr : LatticePolytope.ehrhartSeries (polarPreorderPolytope E) =
      LatticePolytope.ehrhartSeries (polarPreorderPolytope Eᵒᵈ) := by
    ext q
    rw [LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries,
      ehrCount_eq_of_hasPiecewiseUnimodularOppositeMap h q]
  rw [polarPreorderOppositeConjectureFor_iff, LatticePolytope.hStarPoly_def,
    LatticePolytope.hStarPoly_def, affineDim_polarPreorderPolytope E,
    affineDim_polarPreorderPolytope Eᵒᵈ, Fintype.card_orderDual, LatticePolytope.hStarPolyAt_def,
    LatticePolytope.hStarPolyAt_def, hehr]

/-- Every self-dual finite preorder ($E \simeq_o E^{\mathrm{op}}$) unconditionally satisfies
`Order.HasMutationOppositeMap E` via a single unimodular permutation matrix step. -/
theorem hasMutationOppositeMap_of_selfDual {E : Type*} [Preorder E] [Fintype E]
    (e : E ≃o Eᵒᵈ) : HasMutationOppositeMap E := by
  classical
  let σ : Equiv.Perm E := e.toEquiv.trans OrderDual.ofDual
  let T : (E → ℝ) ≃ₜ (E → ℝ) :=
    { toFun := fun z ↦ z ∘ σ.symm
      invFun := fun w ↦ w ∘ σ
      left_inv := fun z ↦ funext fun i ↦ by simp [σ]
      right_inv := fun w ↦ funext fun i ↦ by simp [σ]
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ.symm i)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ i) }
  let M : Matrix E E ℤ := Matrix.submatrix (1 : Matrix E E ℤ) σ.symm id
  have hM_det : (let _ := Classical.decEq E; IsUnit M.det) := by
    dsimp only
    have hcongr : ∀ d₁ d₂ : DecidableEq E,
        @Matrix.det E d₁ inferInstance ℤ inferInstance M =
          @Matrix.det E d₂ inferInstance ℤ inferInstance M :=
      fun d₁ d₂ ↦ by rw [Subsingleton.elim d₁ d₂]
    rw [hcongr (Classical.decEq E) inferInstance]
    dsimp only [M]
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
    exact (Equiv.Perm.sign σ.symm).isUnit
  have hM_apply : ∀ z : E → ℝ, T z = fun i ↦ ∑ j : E, (M i j : ℝ) * z j := fun z ↦ funext fun i ↦ by
    change z (σ.symm i) = ∑ j : E, ((1 : Matrix E E ℤ) (σ.symm i) j : ℝ) * z j
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hpu : IsPiecewiseUnimodular T :=
    ⟨Unit, inferInstance, fun _ ↦ Set.univ, fun _ ↦ M,
      fun _ ↦ ⟨0, Fin.elim0, by ext z; simp⟩,
      by ext z; simp,
      fun _ ↦ hM_det,
      fun _ z _ ↦ hM_apply z⟩
  have himg : T '' polarPreorderPolytope E = polarPreorderPolytope Eᵒᵈ := by
    have hre := reindexPolytope_polarPreorderPolytope e
    let toD (v : E → ℝ) : Eᵒᵈ → ℝ := fun j ↦ v (OrderDual.ofDual j)
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      have hmem : toD (T z) ∈
          LatticePolytope.reindexPolytope e.toEquiv (polarPreorderPolytope E) := by
        rw [LatticePolytope.mem_reindexPolytope]
        convert hz using 1; funext i; simp [toD, T, σ]
      exact hre ▸ hmem
    · intro hw
      have hmem : toD w ∈
          LatticePolytope.reindexPolytope e.toEquiv (polarPreorderPolytope E) :=
        hre.symm ▸ hw
      rw [LatticePolytope.mem_reindexPolytope] at hmem
      exact ⟨w ∘ σ, hmem, funext fun i ↦ by simp [T, σ]⟩
  refine ⟨T, 1, fun _ ↦ T, ![polarPreorderPolytope E, polarPreorderPolytope Eᵒᵈ],
    fun _ _ ↦ rfl, hpu, himg, fun _ ↦ Or.inl ⟨M, hM_det, hM_apply⟩, rfl, ?_, ?_, rfl⟩
  · intro r; fin_cases r; exact himg.symm
  · intro r; fin_cases r
    · exact convex_polarPreorderPolytope E
    · exact convex_polarPreorderPolytope Eᵒᵈ

/-- Every self-dual finite preorder ($E \simeq_o E^{\mathrm{op}}$) unconditionally satisfies
`Order.HasPiecewiseUnimodularOppositeMap E`. -/
theorem hasPiecewiseUnimodularOppositeMap_of_selfDual {E : Type*} [Preorder E] [Fintype E]
    (e : E ≃o Eᵒᵈ) : HasPiecewiseUnimodularOppositeMap E :=
  (hasMutationOppositeMap_of_selfDual e).hasPiecewiseUnimodularOppositeMap

/-- Unconditional witness on the two-element chain `Fin 2` for `Order.HasMutationOppositeMap`. -/
theorem hasMutationOppositeMap_fin_two : HasMutationOppositeMap (Fin 2) :=
  hasMutationOppositeMap_of_selfDual Fin.revOrderIso.symm

/-- Unconditional witness on the two-element chain `Fin 2` for
`Order.HasPiecewiseUnimodularOppositeMap`. -/
theorem hasPiecewiseUnimodularOppositeMap_fin_two : HasPiecewiseUnimodularOppositeMap (Fin 2) :=
  hasMutationOppositeMap_fin_two.hasPiecewiseUnimodularOppositeMap

end OppositeGeometryProblem

end Papers.arxiv_2609_28507
