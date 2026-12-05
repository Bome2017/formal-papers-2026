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

public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Boolean Functions, Design Automorphisms, Algebraic Degree, and Bent Functions

Formalizes the Boolean-function and design-automorphism preliminaries from `arXiv:2609.13968v1`:

1. **Boolean functions and Maiorana--McFarland class**: standard inner product over
   `ZMod 2`, general Maiorana--McFarland functions `maioranaMcFarland`, canonical form
   `canonicalMM`, and membership predicate `IsMaioranaMcFarland`.
2. **Design automorphisms and 2-transitive actions**: `MulAction` of `BlockIncidence.Aut` on
   points, set-level automorphism subgroups `blockSetAutSubgroup` and their isomorphism with
   `BlockIncidence.Aut` for simple block families, design-isomorphism transfer of multiple
   pretransitivity, and `IsTwoTransitiveAction`.
3. **Algebraic degree and EA-equivalence**: algebraic degree `algDegree` via
   `BooleanFunction.anfCoeff`, multilinear polynomial characterization, invariance under affine
   coordinate changes, and `IsEAEquivalent` (including the `GL` matrix form and degree invariance).
4. **Walsh--Hadamard transform and Dillon's theorem**: integer Walsh--Hadamard transform
   `walshHadamard`, `IsBentAt`, product-space bentness `IsProdBent`, existence and uniqueness of the
   dual bent function, and Dillon's Maiorana--McFarland bent theorem.

## Main declarations

- `maioranaMcFarland`, `canonicalMM`, `IsMaioranaMcFarland`, `not_isMaioranaMcFarland_zero`:
  Maiorana--McFarland Boolean functions and canonical forms.
- `instMulActionAut`, `IsBlockSetAut`, `blockSetAutSubgroup`, `autToBlockSetAutHom`,
  `autEquivBlockSetAut`, `Iso.autCongr`, `Iso.isMultiplyPretransitive_iff`,
  `IsTwoTransitiveAction`, `isTwoTransitiveAction_iff_forall_distinct`,
  `isTwoTransitiveAction_iff_isPretransitive_distinctPairs`, `Iso.isTwoTransitiveAction_iff`:
  design automorphism actions, set-level isomorphism for simple designs, and 2-transitivity
  characterizations.
- `algDegree`, `algDegree_eq_totalDegree_anfPoly`, `algDegree_le_iff_exists_mvPolynomial`,
  `IsEAEquivalent`, `isEAEquivalent_iff_matrix`, `IsEAEquivalent.algDegree_le_iff`,
  `IsEAEquivalent.algDegree_eq`: algebraic degree, polynomial characterization, and EA-equivalence.
- `zmod2Sign`, `walshHadamard`, `IsBentAt`, `prodWalshHadamard`, `IsProdBent`, `bentDual`,
  `existsUnique_dual_of_isBentAt`, `prodBentDual`, `existsUnique_prodDual_of_isProdBent`,
  `isProdBent_maioranaMcFarland`, `isProdBent_canonicalMM`: Walsh--Hadamard transform, bent
  functions, duals, and Dillon's Maiorana--McFarland theorem.

## Source correspondence

Sections I and II-A of `proof_.tex` (`arXiv:2609.13968v1`):

- Section I (equation (1)): `maioranaMcFarland`, `canonicalMM`, `IsMaioranaMcFarland`.
- Section I-A (incidences): `IsBlockSetAut`,
  `blockSetAutSubgroup`, `autEquivBlockSetAut`, `IsTwoTransitiveAction`, `IsEAEquivalent`.
- Section II-A (equations (3)--(4)): `algDegree`, `walshHadamard`, `IsBentAt`, `IsProdBent`,
  `bentDual`, `isProdBent_maioranaMcFarland`, `isProdBent_canonicalMM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13968

open BooleanFunction BlockIncidence
open scoped Matrix

/-! ### 1. Boolean Functions and the Maiorana--McFarland Class -/

section ZMod2Helpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_one_mul_self (a : ZMod 2) : (a + 1) * a = 0 := by
  fin_cases a <;> decide

private lemma linearMap_eq_dotProduct {ι : Type*} [Fintype ι]
    (L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : ι → ZMod 2) :
    L x = dotProduct (fun i ↦ by classical exact L (Pi.single i 1)) x := by
  classical
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end ZMod2Helpers

section MaioranaMcFarland

variable {ι : Type*} [Fintype ι]

/-- Maiorana--McFarland Boolean function `(x, z) ↦ z ⬝ᵥ π x + g x` on
`(ι → ZMod 2) × (ι → ZMod 2)`. -/
def maioranaMcFarland (π : (ι → ZMod 2) → (ι → ZMod 2)) (g : (ι → ZMod 2) → ZMod 2)
    (p : (ι → ZMod 2) × (ι → ZMod 2)) : ZMod 2 :=
  dotProduct p.2 (π p.1) + g p.1

/-- Definitional unfolding of `BooleanFunction.maioranaMcFarland`. -/
lemma maioranaMcFarland_def (π : (ι → ZMod 2) → (ι → ZMod 2)) (g : (ι → ZMod 2) → ZMod 2)
    (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    maioranaMcFarland π g p = dotProduct p.2 (π p.1) + g p.1 := rfl

/-- Pointwise evaluation of `BooleanFunction.maioranaMcFarland`. -/
@[simp, grind =] lemma maioranaMcFarland_apply (π : (ι → ZMod 2) → (ι → ZMod 2))
    (g : (ι → ZMod 2) → ZMod 2) (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    maioranaMcFarland π g p = dotProduct p.2 (π p.1) + g p.1 := rfl

/-- Canonical Maiorana--McFarland Boolean function `(x, y) ↦ x ⬝ᵥ y + g y` on
`(ι → ZMod 2) × (ι → ZMod 2)`. -/
def canonicalMM (g : (ι → ZMod 2) → ZMod 2) (p : (ι → ZMod 2) × (ι → ZMod 2)) : ZMod 2 :=
  dotProduct p.1 p.2 + g p.2

/-- Definitional unfolding of `BooleanFunction.canonicalMM`. -/
lemma canonicalMM_def (g : (ι → ZMod 2) → ZMod 2) (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    canonicalMM g p = dotProduct p.1 p.2 + g p.2 := rfl

/-- Pointwise evaluation of `BooleanFunction.canonicalMM`. -/
@[simp, grind =] lemma canonicalMM_apply (g : (ι → ZMod 2) → ZMod 2)
    (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    canonicalMM g p = dotProduct p.1 p.2 + g p.2 := rfl

/-- Swapping coordinates turns `canonicalMM g` into `maioranaMcFarland id g`. -/
lemma canonicalMM_comp_swap (g : (ι → ZMod 2) → ZMod 2) :
    canonicalMM g ∘ Prod.swap = maioranaMcFarland id g := by
  ext ⟨x, z⟩
  simp [dotProduct_comm]

/-- A Boolean function on `(ι → ZMod 2) × (ι → ZMod 2)` belongs to the Maiorana--McFarland class
if it equals `maioranaMcFarland π g` for some bijection `π` and Boolean function `g`. -/
def IsMaioranaMcFarland (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ (π : (ι → ZMod 2) → (ι → ZMod 2)) (g : (ι → ZMod 2) → ZMod 2),
    Function.Bijective π ∧ f = maioranaMcFarland π g

/-- Definitional unfolding of `BooleanFunction.IsMaioranaMcFarland`. -/
lemma isMaioranaMcFarland_def (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) :
    IsMaioranaMcFarland f =
      ∃ (π : (ι → ZMod 2) → (ι → ZMod 2)) (g : (ι → ZMod 2) → ZMod 2),
        Function.Bijective π ∧ f = maioranaMcFarland π g := rfl

/-- Logical characterization of `BooleanFunction.IsMaioranaMcFarland`. -/
@[simp, grind =] lemma isMaioranaMcFarland_iff
    {f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2} :
    IsMaioranaMcFarland f ↔
      ∃ (π : (ι → ZMod 2) → (ι → ZMod 2)) (g : (ι → ZMod 2) → ZMod 2),
        Function.Bijective π ∧ f = maioranaMcFarland π g := Iff.rfl

/-- Every `maioranaMcFarland π g` with bijective `π` lies in `IsMaioranaMcFarland`. -/
theorem isMaioranaMcFarland_maioranaMcFarland {π : (ι → ZMod 2) → (ι → ZMod 2)}
    (hπ : Function.Bijective π) (g : (ι → ZMod 2) → ZMod 2) :
    IsMaioranaMcFarland (maioranaMcFarland π g) :=
  ⟨π, g, hπ, rfl⟩

/-- Swapping the coordinates of `canonicalMM g` lies in `IsMaioranaMcFarland`. -/
theorem isMaioranaMcFarland_canonicalMM_comp_swap (g : (ι → ZMod 2) → ZMod 2) :
    IsMaioranaMcFarland (canonicalMM g ∘ Prod.swap) := by
  rw [canonicalMM_comp_swap]
  exact isMaioranaMcFarland_maioranaMcFarland Function.bijective_id g

/-- For nonempty `ι`, the zero function is not in the Maiorana--McFarland class. -/
theorem not_isMaioranaMcFarland_zero [Nonempty ι] :
    ¬ IsMaioranaMcFarland (0 : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) := by
  classical
  rintro ⟨π, g, hπ, h0⟩
  have hg : ∀ x, g x = 0 := fun x ↦ by
    have hx := congr_fun h0 (x, 0)
    simpa using hx.symm
  have hpi : ∀ x, π x = 0 := fun x ↦ by
    ext i
    have hx := congr_fun h0 (x, Pi.single i 1)
    simp only [Pi.zero_apply, maioranaMcFarland_apply, hg x, add_zero, single_dotProduct,
      one_mul] at hx
    exact hx.symm
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hneq : (0 : ι → ZMod 2) ≠ Pi.single i₀ 1 := fun h ↦ by
    have := congr_fun h i₀
    simp at this
  exact hneq (hπ.injective ((hpi 0).trans (hpi (Pi.single i₀ 1)).symm))

end MaioranaMcFarland

/-! ### 2. Incidence Automorphisms, Block-Set Automorphisms, and 2-Transitive Actions -/

section AutActionAndBlockSet

variable {P B : Type*}

/-- Canonical action of `BlockIncidence.Aut blocks` on the point set `P` via `g.pointEquiv`. -/
instance instMulActionAut (blocks : B → Finset P) : MulAction (Aut blocks) P :=
  MulAction.compHom P (autToPointPerm blocks)

/-- Point action of `g : BlockIncidence.Aut blocks` evaluates `g.pointEquiv`. -/
@[simp, grind =] lemma aut_smul_eq {blocks : B → Finset P} (g : Aut blocks) (x : P) :
    g • x = g.pointEquiv x := rfl

/-- Set-level block-preservation predicate for a permutation `π` of `P` on `B : Finset (Finset P)`.
-/
def IsBlockSetAut (B : Finset (Finset P)) (π : Equiv.Perm P) : Prop :=
  ∀ s : Finset P, s ∈ B ↔ s.map π.toEmbedding ∈ B

/-- Definitional unfolding of `BlockIncidence.IsBlockSetAut`. -/
lemma isBlockSetAut_def (B : Finset (Finset P)) (π : Equiv.Perm P) :
    IsBlockSetAut B π = ∀ s : Finset P, s ∈ B ↔ s.map π.toEmbedding ∈ B := rfl

/-- Characterization of `BlockIncidence.IsBlockSetAut`. -/
@[simp, grind =] lemma isBlockSetAut_iff (B : Finset (Finset P)) (π : Equiv.Perm P) :
    IsBlockSetAut B π ↔ ∀ s : Finset P, s ∈ B ↔ s.map π.toEmbedding ∈ B := Iff.rfl

private lemma finset_map_perm_mul (s : Finset P) (π₁ π₂ : Equiv.Perm P) :
    s.map (π₁ * π₂).toEmbedding = (s.map π₂.toEmbedding).map π₁.toEmbedding := by
  ext x
  simp only [Finset.mem_map_equiv]
  rfl

private lemma finset_map_perm_inv_mul (s : Finset P) (π : Equiv.Perm P) :
    (s.map π⁻¹.toEmbedding).map π.toEmbedding = s := by
  ext x
  simp [Equiv.Perm.inv_def]

/-- The identity permutation preserves any block set `B`. -/
lemma isBlockSetAut_one (B : Finset (Finset P)) : IsBlockSetAut B 1 := fun s ↦ by
  simp [Equiv.Perm.one_def]

/-- Composition of set-level block automorphisms is a set-level block automorphism. -/
lemma IsBlockSetAut.mul {B : Finset (Finset P)} {π₁ π₂ : Equiv.Perm P}
    (h₁ : IsBlockSetAut B π₁) (h₂ : IsBlockSetAut B π₂) : IsBlockSetAut B (π₁ * π₂) := by
  intro s
  rw [finset_map_perm_mul]
  exact (h₂ s).trans (h₁ (s.map π₂.toEmbedding))

/-- The inverse of a set-level block automorphism is a set-level block automorphism. -/
lemma IsBlockSetAut.inv {B : Finset (Finset P)} {π : Equiv.Perm P} (h : IsBlockSetAut B π) :
    IsBlockSetAut B π⁻¹ := by
  intro s
  have h' := h (s.map π⁻¹.toEmbedding)
  rw [finset_map_perm_inv_mul] at h'
  exact h'.symm

/-- Subgroup of `Equiv.Perm P` preserving the block set `B : Finset (Finset P)`. -/
def blockSetAutSubgroup (B : Finset (Finset P)) : Subgroup (Equiv.Perm P) where
  carrier := {π : Equiv.Perm P | IsBlockSetAut B π}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := isBlockSetAut_one B
  inv_mem' h := h.inv

/-- Definitional carrier equality for `BlockIncidence.blockSetAutSubgroup`. -/
lemma blockSetAutSubgroup_def (B : Finset (Finset P)) :
    (blockSetAutSubgroup B : Set (Equiv.Perm P)) = {π : Equiv.Perm P | IsBlockSetAut B π} := rfl

/-- Membership characterization for `BlockIncidence.blockSetAutSubgroup`. -/
@[simp, grind =] lemma mem_blockSetAutSubgroup_iff {B : Finset (Finset P)} {π : Equiv.Perm P} :
    π ∈ blockSetAutSubgroup B ↔ IsBlockSetAut B π := Iff.rfl

/-- Every automorphism of an indexed block family `blocks : B → Finset P` induces a permutation
preserving the block image `Finset.univ.image blocks`. -/
theorem Aut.pointEquiv_mem_blockSetAutSubgroup [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} (g : Aut blocks) :
    g.pointEquiv ∈ blockSetAutSubgroup (Finset.univ.image blocks) := by
  rw [mem_blockSetAutSubgroup_iff, isBlockSetAut_iff]
  intro s
  constructor
  · intro hs
    rcases Finset.mem_image.mp hs with ⟨b, -, rfl⟩
    rw [Iso.blocks_map_eq g.toIso b]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro hs
    rcases Finset.mem_image.mp hs with ⟨b', -, hb'⟩
    have hb := Iso.blocks_map_eq g.toIso ((Iso.blockEquiv g.toIso).symm b')
    rw [(Iso.blockEquiv g.toIso).apply_symm_apply, hb'] at hb
    rw [Finset.map_injective g.pointEquiv.toEmbedding hb.symm]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Canonical homomorphism from `BlockIncidence.Aut blocks` to the set-level automorphism
subgroup of `Finset.univ.image blocks`. -/
def autToBlockSetAutHom [Fintype B] [DecidableEq P] (blocks : B → Finset P) :
    Aut blocks →* blockSetAutSubgroup (Finset.univ.image blocks) where
  toFun g := ⟨g.pointEquiv, Aut.pointEquiv_mem_blockSetAutSubgroup g⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Definitional unfolding of `BlockIncidence.autToBlockSetAutHom`. -/
lemma autToBlockSetAutHom_def [Fintype B] [DecidableEq P] (blocks : B → Finset P) :
    autToBlockSetAutHom blocks =
      ⟨⟨fun g ↦ ⟨g.pointEquiv, Aut.pointEquiv_mem_blockSetAutSubgroup g⟩, Subtype.ext rfl⟩,
        fun _ _ ↦ Subtype.ext rfl⟩ := rfl

/-- Underlying permutation of `BlockIncidence.autToBlockSetAutHom`. -/
@[simp, grind =] lemma autToBlockSetAutHom_apply [Fintype B] [DecidableEq P]
    (blocks : B → Finset P) (g : Aut blocks) :
    (autToBlockSetAutHom blocks g : Equiv.Perm P) = g.pointEquiv := rfl

/-- When `blocks : B → Finset P` is simple (`BlockIncidence.IsSimple blocks`),
`autToBlockSetAutHom` lifts to a group isomorphism with `blockSetAutSubgroup`. -/
noncomputable def autEquivBlockSetAut [Fintype B] [DecidableEq P] {blocks : B → Finset P}
    (hs : IsSimple blocks) :
    Aut blocks ≃* blockSetAutSubgroup (Finset.univ.image blocks) :=
  MulEquiv.ofBijective (autToBlockSetAutHom blocks)
    ⟨fun g₁ g₂ h ↦ by
        have hp : g₁.pointEquiv = g₂.pointEquiv := congrArg Subtype.val h
        have hblk : Iso.blockEquiv g₁.toIso = Iso.blockEquiv g₂.toIso := by
          ext b
          apply hs
          rw [← Iso.blocks_map_eq g₁.toIso b, ← Iso.blocks_map_eq g₂.toIso b, hp]
        refine Configuration.Collineation.ext hp ?_
        ext l
        exact congrFun (congrArg DFunLike.coe hblk) l.index,
      fun ⟨π, hπ⟩ ↦ by
        have hmem : ∀ b : B, ∃ b' : B, blocks b' = (blocks b).map π.toEmbedding := fun b ↦ by
          have hb := (hπ (blocks b)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ b))
          rcases Finset.mem_image.mp hb with ⟨b', -, hb'⟩
          exact ⟨b', hb'⟩
        let f : B → B := fun b ↦ Classical.choose (hmem b)
        have hf_spec : ∀ b : B, blocks (f b) = (blocks b).map π.toEmbedding :=
          fun b ↦ Classical.choose_spec (hmem b)
        have hf_inj : Function.Injective f := fun b₁ b₂ hb ↦ hs (Finset.map_injective π.toEmbedding
          ((hf_spec b₁).symm.trans (hb ▸ hf_spec b₂)))
        have hf_surj : Function.Surjective f := fun b' ↦ by
          have hb' := (hπ ((blocks b').map π⁻¹.toEmbedding)).mpr (by
            rw [finset_map_perm_inv_mul]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b'))
          rcases Finset.mem_image.mp hb' with ⟨b, -, hb⟩
          refine ⟨b, hs ?_⟩
          rw [hf_spec b, hb, finset_map_perm_inv_mul]
        let bEquiv : Equiv.Perm B := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
        refine ⟨Aut.mkOfEquivs π bEquiv fun x b ↦ ?_, Subtype.ext rfl⟩
        change π x ∈ blocks (f b) ↔ x ∈ blocks b
        rw [hf_spec b, Finset.mem_map_equiv]
        simp⟩

/-- Definitional unfolding of `BlockIncidence.autEquivBlockSetAut`. -/
lemma autEquivBlockSetAut_def [Fintype B] [DecidableEq P] {blocks : B → Finset P}
    (hs : IsSimple blocks) :
    (autEquivBlockSetAut hs).toMonoidHom = autToBlockSetAutHom blocks := rfl

/-- Forward evaluation of `BlockIncidence.autEquivBlockSetAut`. -/
@[simp, grind =] lemma autEquivBlockSetAut_apply [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} (hs : IsSimple blocks) (g : Aut blocks) :
    (autEquivBlockSetAut hs g : Equiv.Perm P) = g.pointEquiv := rfl

/-- Action compatibility for `BlockIncidence.autEquivBlockSetAut`. -/
lemma autEquivBlockSetAut_smul [Fintype B] [DecidableEq P] {blocks : B → Finset P}
    (hs : IsSimple blocks) (g : Aut blocks) (x : P) :
    autEquivBlockSetAut hs g • x = g • x := rfl

end AutActionAndBlockSet

section IsoTransfer

variable {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}

/-- Conjugating an automorphism of `blocks₁` by an incidence isomorphism `e : Iso blocks₁ blocks₂`
yields a group isomorphism `Aut blocks₁ ≃* Aut blocks₂`. -/
def Iso.autCongr (e : Iso blocks₁ blocks₂) : Aut blocks₁ ≃* Aut blocks₂ where
  toFun g := ⟨(e.symm.trans g.toIso).trans e⟩
  invFun h := ⟨(e.trans h.toIso).trans e.symm⟩
  left_inv g := by
    ext x
    · simp
    · simp
  right_inv h := by
    ext y
    · simp
    · simp
  map_mul' g₁ g₂ := by
    ext y
    · simp
    · simp

/-- Definitional unfolding of `Iso.autCongr`. -/
lemma Iso.autCongr_def (e : Iso blocks₁ blocks₂) (g : Aut blocks₁) :
    Iso.autCongr e g = ⟨(e.symm.trans g.toIso).trans e⟩ := rfl

/-- Point permutation of `Iso.autCongr e g`. -/
@[simp, grind =] lemma Iso.autCongr_apply_pointEquiv (e : Iso blocks₁ blocks₂) (g : Aut blocks₁)
    (y : P₂) :
    (Iso.autCongr e g).pointEquiv y = e.pointEquiv (g.pointEquiv (e.pointEquiv.symm y)) := rfl

/-- Point permutation of `(Iso.autCongr e).symm h`. -/
@[simp, grind =] lemma Iso.autCongr_symm_apply_pointEquiv (e : Iso blocks₁ blocks₂)
    (h : Aut blocks₂) (x : P₁) :
    ((Iso.autCongr e).symm h).pointEquiv x = e.pointEquiv.symm (h.pointEquiv (e.pointEquiv x)) :=
  rfl

/-- Equivariance of `e.pointEquiv` with respect to `Iso.autCongr e`. -/
lemma Iso.autCongr_smul (e : Iso blocks₁ blocks₂) (g : Aut blocks₁) (x : P₁) :
    (Iso.autCongr e g) • (e.pointEquiv x) = e.pointEquiv (g • x) := by
  simp [aut_smul_eq]

/-- An incidence isomorphism `e : Iso blocks₁ blocks₂` preserves `k`-pretransitivity of the point
automorphism action for every `k : ℕ`. -/
theorem Iso.isMultiplyPretransitive_iff (e : Iso blocks₁ blocks₂) (k : ℕ) :
    MulAction.IsMultiplyPretransitive (Aut blocks₁) P₁ k ↔
      MulAction.IsMultiplyPretransitive (Aut blocks₂) P₂ k := by
  let f : P₁ →ₑ[Iso.autCongr e] P₂ :=
    { toFun := e.pointEquiv
      map_smul' := fun g x ↦ (Iso.autCongr_smul e g x).symm }
  exact MulAction.IsPretransitive.of_embedding_congr (f := f) (n := Fin k)
    (Iso.autCongr e).surjective e.pointEquiv.bijective

/-- An incidence isomorphism `e : Iso blocks₁ blocks₂` transfers `2`-pretransitivity of the point
automorphism action. -/
theorem Iso.isMultiplyPretransitive_two (e : Iso blocks₁ blocks₂)
    [MulAction.IsMultiplyPretransitive (Aut blocks₁) P₁ 2] :
    MulAction.IsMultiplyPretransitive (Aut blocks₂) P₂ 2 :=
  (Iso.isMultiplyPretransitive_iff e 2).mp ‹_›

end IsoTransfer

section TwoTransitive

/-- A group action of `G` on a finite set `X` is `2`-transitive if `2 ≤ Fintype.card X` and the
action is `2`-pretransitive. -/
def IsTwoTransitiveAction (G X : Type*) [Group G] [MulAction G X] [Fintype X] : Prop :=
  2 ≤ Fintype.card X ∧ MulAction.IsMultiplyPretransitive G X 2

variable {G X : Type*} [Group G] [MulAction G X]

/-- Definitional unfolding of `IsTwoTransitiveAction`. -/
lemma isTwoTransitiveAction_def [Fintype X] :
    IsTwoTransitiveAction G X = (2 ≤ Fintype.card X ∧ MulAction.IsMultiplyPretransitive G X 2) :=
  rfl

/-- Characterization of `IsTwoTransitiveAction`. -/
@[simp, grind =] lemma isTwoTransitiveAction_iff [Fintype X] :
    IsTwoTransitiveAction G X ↔ 2 ≤ Fintype.card X ∧ MulAction.IsMultiplyPretransitive G X 2 :=
  Iff.rfl

/-- Characterization of `2`-transitivity via sending any ordered pair of distinct elements to any
other ordered pair of distinct elements. -/
theorem isTwoTransitiveAction_iff_forall_distinct [Fintype X] :
    IsTwoTransitiveAction G X ↔
      2 ≤ Fintype.card X ∧
        ∀ {x₁ x₂ y₁ y₂ : X}, x₁ ≠ x₂ → y₁ ≠ y₂ → ∃ g : G, g • x₁ = y₁ ∧ g • x₂ = y₂ := by
  rw [isTwoTransitiveAction_iff, MulAction.is_two_pretransitive_iff]

/-- Induced diagonal action of `G` on the set `{p : X × X // p.1 ≠ p.2}` of ordered distinct
pairs. -/
instance instMulActionDistinctPairs : MulAction G {p : X × X // p.1 ≠ p.2} where
  smul g p := ⟨g • p.1, fun h ↦ p.2 (MulAction.injective g h)⟩
  one_smul p := Subtype.ext (one_smul G p.1)
  mul_smul g₁ g₂ p := Subtype.ext (mul_smul g₁ g₂ p.1)

/-- Pointwise evaluation of the action on `{p : X × X // p.1 ≠ p.2}`. -/
@[simp, grind =] lemma distinctPairs_smul_val (g : G) (p : {p : X × X // p.1 ≠ p.2}) :
    (g • p).1 = g • p.1 := rfl

/-- `2`-pretransitivity of `G` on `X` is equivalent to transitivity on ordered distinct pairs
`{p : X × X // p.1 ≠ p.2}`. -/
theorem isMultiplyPretransitive_two_iff_isPretransitive_distinctPairs :
    MulAction.IsMultiplyPretransitive G X 2 ↔
      MulAction.IsPretransitive G {p : X × X // p.1 ≠ p.2} := by
  rw [MulAction.is_two_pretransitive_iff, MulAction.isPretransitive_iff]
  constructor
  · intro h p q
    obtain ⟨g, h₁, h₂⟩ := h p.2 q.2
    exact ⟨g, Subtype.ext (Prod.ext h₁ h₂)⟩
  · intro h x₁ x₂ y₁ y₂ hx hy
    obtain ⟨g, hg⟩ := h ⟨(x₁, x₂), hx⟩ ⟨(y₁, y₂), hy⟩
    have hv := congrArg Subtype.val hg
    exact ⟨g, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

/-- `2`-transitivity of `G` on a finite set `X` is equivalent to `2 ≤ Fintype.card X` together
with transitivity on `{p : X × X // p.1 ≠ p.2}`. -/
theorem isTwoTransitiveAction_iff_isPretransitive_distinctPairs [Fintype X] :
    IsTwoTransitiveAction G X ↔
      2 ≤ Fintype.card X ∧ MulAction.IsPretransitive G {p : X × X // p.1 ≠ p.2} := by
  rw [isTwoTransitiveAction_iff, isMultiplyPretransitive_two_iff_isPretransitive_distinctPairs]

end TwoTransitive

/-- An incidence isomorphism transfers `IsTwoTransitiveAction` for finite point sets. -/
theorem Iso.isTwoTransitiveAction_iff {P₁ B₁ P₂ B₂ : Type*} [Fintype P₁] [Fintype P₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    IsTwoTransitiveAction (Aut blocks₁) P₁ ↔
      IsTwoTransitiveAction (Aut blocks₂) P₂ := by
  rw [isTwoTransitiveAction_def, isTwoTransitiveAction_def,
    Fintype.card_congr e.pointEquiv, Iso.isMultiplyPretransitive_iff e 2]

/-! ### 3. Algebraic Degree and Extended Affine Equivalence -/

section AlgDegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The algebraic degree of a Boolean function `f : (ι → ZMod 2) → ZMod 2`, defined as the
maximum cardinality of `S : Finset ι` with nonzero ANF coefficient `anfCoeff f S`. -/
def algDegree (f : (ι → ZMod 2) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun S : Finset ι ↦ anfCoeff f S ≠ 0).sup Finset.card

/-- Definitional unfolding of `BooleanFunction.algDegree`. -/
lemma algDegree_def (f : (ι → ZMod 2) → ZMod 2) :
    algDegree f = (Finset.univ.filter fun S : Finset ι ↦ anfCoeff f S ≠ 0).sup Finset.card := rfl

private noncomputable def finsetMonom {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma finsetMonom_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    finsetMonom S i = if i ∈ S then 1 else 0 := by
  rw [finsetMonom]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

private lemma finsetMonom_injective {σ : Type*} :
    Function.Injective (finsetMonom (σ := σ)) := by
  classical
  intro S T h
  ext i
  have hi := congr_fun (congrArg DFunLike.coe h) i
  simp only [finsetMonom_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

private lemma finsetMonom_sum {σ : Type*} (S : Finset σ) :
    (finsetMonom S).sum (fun _ e ↦ e) = S.card := by
  classical
  rw [finsetMonom]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha, Nat.add_comm]

private lemma prod_X_eq_monomial_finsetMonom {σ : Type*} (S : Finset σ) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) =
      MvPolynomial.monomial (finsetMonom S) 1 := by
  classical
  rw [finsetMonom]
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma totalDegree_monomial_le {σ : Type*} (s : σ →₀ ℕ) (c : ZMod 2) :
    (MvPolynomial.monomial s c).totalDegree ≤ s.sum (fun _ e ↦ e) := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hms := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hms
  exact le_rfl

private lemma anfPoly_coeff_finsetMonom (f : (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    (anfPoly f).coeff (finsetMonom S) = anfCoeff f S := by
  rw [anfPoly_def, MvPolynomial.coeff_sum]
  refine (Finset.sum_eq_single S (fun T _ hTS ↦ ?_) (fun h ↦ absurd (Finset.mem_univ S) h)).trans
    ?_
  · rw [prod_X_eq_monomial_finsetMonom, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    simp [finsetMonom_injective.ne hTS]
  · rw [prod_X_eq_monomial_finsetMonom, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    simp

private lemma anfPoly_support_eq (f : (ι → ZMod 2) → ZMod 2) :
    (anfPoly f).support =
      (Finset.univ.filter fun S : Finset ι ↦ anfCoeff f S ≠ 0).image finsetMonom := by
  ext m
  simp only [MvPolynomial.mem_support_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro hm
    rw [anfPoly_def, MvPolynomial.coeff_sum] at hm
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [prod_X_eq_monomial_finsetMonom, MvPolynomial.C_mul_monomial,
      MvPolynomial.coeff_monomial] at hS
    split_ifs at hS with hmS
    · subst hmS
      rw [mul_one] at hS
      exact ⟨S, hS, rfl⟩
    · exact absurd rfl hS
  · rintro ⟨S, hS, rfl⟩
    rwa [anfPoly_coeff_finsetMonom]

/-- `BooleanFunction.algDegree f` equals the polynomial `totalDegree` of `anfPoly f`. -/
theorem algDegree_eq_totalDegree_anfPoly (f : (ι → ZMod 2) → ZMod 2) :
    algDegree f = (anfPoly f).totalDegree := by
  rw [MvPolynomial.totalDegree, anfPoly_support_eq, Finset.sup_image]
  refine Finset.sup_congr rfl fun S _ ↦ ?_
  exact (finsetMonom_sum S).symm

/-- `algDegree f ≤ d` iff all ANF coefficients of subsets of size `> d` vanish. -/
theorem algDegree_le_iff {f : (ι → ZMod 2) → ZMod 2} {d : ℕ} :
    algDegree f ≤ d ↔ ∀ S : Finset ι, d < S.card → anfCoeff f S = 0 := by
  rw [algDegree_def, Finset.sup_le_iff]
  constructor
  · intro h S hS
    by_contra hne
    exact absurd (h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)) (Nat.not_le_of_gt hS)
  · intro h S hS
    rw [Finset.mem_filter] at hS
    by_contra hlt
    exact hS.2 (h S (Nat.lt_of_not_ge hlt))

/-- If `anfCoeff f S ≠ 0`, then `S.card ≤ algDegree f`. -/
theorem le_algDegree_of_anfCoeff_ne_zero {f : (ι → ZMod 2) → ZMod 2} {S : Finset ι}
    (h : anfCoeff f S ≠ 0) : S.card ≤ algDegree f :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)

/-- Subadditivity of `BooleanFunction.algDegree` under pointwise sum. -/
theorem algDegree_add_le (f g : (ι → ZMod 2) → ZMod 2) :
    algDegree (f + g) ≤ max (algDegree f) (algDegree g) := by
  rw [algDegree_le_iff]
  intro S hS
  have hf : anfCoeff f S = 0 := algDegree_le_iff.mp (le_max_left _ _) S hS
  have hg : anfCoeff g S = 0 := algDegree_le_iff.mp (le_max_right _ _) S hS
  simp only [anfCoeff_def, Pi.add_apply, Finset.sum_add_distrib]
  change anfCoeff f S + anfCoeff g S = 0
  rw [hf, hg, add_zero]

/-- Constant Boolean functions have algebraic degree `0`. -/
@[simp] theorem algDegree_const (c : ZMod 2) :
    algDegree (fun _ : ι → ZMod 2 ↦ c) = 0 := by
  have hml : IsMultilinearPoly (MvPolynomial.C c : MvPolynomial ι (ZMod 2)) := by
    intro m hm i
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h0
    · subst h0; simp
    · exact absurd rfl hm
  have hanf : anfPoly (fun _ : ι → ZMod 2 ↦ c) = MvPolynomial.C c := by
    simpa using anfPoly_eval_eq_self hml
  rw [algDegree_eq_totalDegree_anfPoly, hanf, MvPolynomial.totalDegree_C]

/-- Affine Boolean functions `x ↦ b ⬝ᵥ x + ε` have algebraic degree at most `1`. -/
theorem algDegree_dotProduct_add_const_le_one (b : ι → ZMod 2) (ε : ZMod 2) :
    algDegree (fun x ↦ dotProduct b x + ε) ≤ 1 := by
  let p : MvPolynomial ι (ZMod 2) := (∑ i : ι, MvPolynomial.C (b i) * MvPolynomial.X i) +
    MvPolynomial.C ε
  have hp_deg : p.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simp)
  have hp_ml : IsMultilinearPoly p := by
    intro m hm j
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm1 | hm2
    · have hsub : m ∈ Finset.biUnion Finset.univ
          (fun i : ι ↦ (MvPolynomial.C (b i) * MvPolynomial.X i).support) :=
        MvPolynomial.support_sum hm1
      rcases Finset.mem_biUnion.mp hsub with ⟨i, -, hi⟩
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial] at hi
      have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hi)
      subst hm_eq
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm2
      split_ifs at hm2 with h0
      · subst h0; simp
      · exact absurd rfl hm2
  have hp_eval : ∀ x : ι → ZMod 2, MvPolynomial.eval x p = dotProduct b x + ε := fun x ↦ by
    simp [p, dotProduct]
  have hanf : anfPoly (fun x ↦ dotProduct b x + ε) = p := by
    have := anfPoly_eval_eq_self hp_ml
    simpa only [hp_eval] using this
  rw [algDegree_eq_totalDegree_anfPoly, hanf]
  exact hp_deg

private lemma pow_eq_self_zmod2_of_pos {a : ZMod 2} {n : ℕ} (hn : 0 < n) : a ^ n = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact zero_pow hn.ne'
  · exact one_pow n

/-- A Boolean function has algebraic degree at most `d` iff it is represented by some multivariate
polynomial over `ZMod 2` of total degree at most `d`. -/
theorem algDegree_le_iff_exists_mvPolynomial {f : (ι → ZMod 2) → ZMod 2} {d : ℕ} :
    algDegree f ≤ d ↔
      ∃ p : MvPolynomial ι (ZMod 2), p.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x p = f x := by
  constructor
  · intro h
    refine ⟨anfPoly f, ?_, eval_anfPoly f⟩
    rwa [← algDegree_eq_totalDegree_anfPoly]
  · rintro ⟨p, hdeg, heval⟩
    let q : MvPolynomial ι (ZMod 2) :=
      ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i
    have hq_ml : IsMultilinearPoly q := by
      intro n hn j
      have hsub : n ∈ p.support.biUnion
          (fun m ↦ (MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i).support) :=
        MvPolynomial.support_sum hn
      rcases Finset.mem_biUnion.mp hsub with ⟨m, -, hm⟩
      rw [prod_X_eq_monomial_finsetMonom, MvPolynomial.C_mul_monomial] at hm
      have hnm := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst hnm
      rw [finsetMonom_apply]
      split_ifs <;> omega
    have hq_eval : ∀ x : ι → ZMod 2, MvPolynomial.eval x q = f x := fun x ↦ by
      rw [← heval x]
      simp only [q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      rw [MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      exact (pow_eq_self_zmod2_of_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).symm
    have hanf : anfPoly f = q := by
      have := anfPoly_eval_eq_self hq_ml
      simpa only [hq_eval] using this
    rw [algDegree_eq_totalDegree_anfPoly, hanf]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
    have hle_m : (m.support.card : ℕ) ≤ m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hterm : (MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i).totalDegree ≤
        m.support.card := by
      rw [prod_X_eq_monomial_finsetMonom, MvPolynomial.C_mul_monomial,
        ← finsetMonom_sum m.support]
      exact totalDegree_monomial_le _ _
    exact hterm.trans (hle_m.trans ((MvPolynomial.le_totalDegree hm).trans hdeg))

private lemma totalDegree_bind₁_le {σ τ : Type*} (q : σ → MvPolynomial τ (ZMod 2))
    (hq : ∀ i, (q i).totalDegree ≤ 1) (p : MvPolynomial σ (ZMod 2)) :
    (MvPolynomial.bind₁ q p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [MvPolynomial.bind₁_monomial]
  have h1 : (MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, q i ^ m i).totalDegree ≤
      (∏ i ∈ m.support, q i ^ m i).totalDegree :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h2 : (∏ i ∈ m.support, q i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * (q i).totalDegree :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans
      (Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _)
  have h3 : ∑ i ∈ m.support, m i * (q i).totalDegree ≤ ∑ i ∈ m.support, m i :=
    Finset.sum_le_sum fun i _ ↦ by
      calc m i * (q i).totalDegree ≤ m i * 1 := Nat.mul_le_mul_left (m i) (hq i)
        _ = m i := Nat.mul_one (m i)
  exact h1.trans (h2.trans (h3.trans (MvPolynomial.le_totalDegree hm)))

/-- Precomposing with an affine map `x ↦ L x + a` does not increase algebraic degree. -/
theorem algDegree_comp_linear_add_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : (ι → ZMod 2) → ZMod 2) (L : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (a : ι → ZMod 2) :
    algDegree (fun x ↦ f (L x + a)) ≤ algDegree f := by
  let q : ι → MvPolynomial κ (ZMod 2) := fun i ↦
    (∑ j : κ, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j) + MvPolynomial.C (a i)
  have hq_deg : ∀ i, (q i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial]
        exact (totalDegree_monomial_le _ _).trans (by simp)) (by simp))
  have hq_eval : ∀ (x : κ → ZMod 2) (i : ι), MvPolynomial.eval x (q i) = (L x + a) i :=
    fun x i ↦ by
      let L_i : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp L
      have hlin := linearMap_eq_dotProduct L_i x
      simp only [q, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Pi.add_apply]
      simp only [L_i, LinearMap.comp_apply, LinearMap.proj_apply, dotProduct] at hlin
      rw [hlin]
      congr!
  refine algDegree_le_iff_exists_mvPolynomial.mpr ⟨MvPolynomial.bind₁ q (anfPoly f), ?_, fun x ↦ ?_⟩
  · exact (totalDegree_bind₁_le q hq_deg (anfPoly f)).trans
      (algDegree_eq_totalDegree_anfPoly f).symm.le
  · have hbind : MvPolynomial.eval x (MvPolynomial.bind₁ q (anfPoly f)) =
        MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (q i)) (anfPoly f) :=
      MvPolynomial.eval₂Hom_bind₁ (RingHom.id (ZMod 2)) x q (anfPoly f)
    have heq : (fun i ↦ MvPolynomial.eval x (q i)) = L x + a :=
      funext fun i ↦ hq_eval x i
    rw [hbind, heq, eval_anfPoly]

end AlgDegree

section EAEquivalence

variable {ι : Type*} [Fintype ι]

/-- Extended affine (EA) equivalence of Boolean functions `f, g : (ι → ZMod 2) → ZMod 2`:
`g x = f (A x + a) + (b ⬝ᵥ x + ε)` for some linear automorphism `A`, vectors `a, b`, and `ε`. -/
def IsEAEquivalent (f g : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (a b : ι → ZMod 2) (ε : ZMod 2),
    ∀ x, g x = f (A x + a) + (dotProduct b x + ε)

/-- Definitional unfolding of `BooleanFunction.IsEAEquivalent`. -/
lemma isEAEquivalent_def (f g : (ι → ZMod 2) → ZMod 2) :
    IsEAEquivalent f g =
      ∃ (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (a b : ι → ZMod 2) (ε : ZMod 2),
        ∀ x, g x = f (A x + a) + (dotProduct b x + ε) := rfl

/-- Characterization of `BooleanFunction.IsEAEquivalent`. -/
@[simp, grind =] lemma isEAEquivalent_iff {f g : (ι → ZMod 2) → ZMod 2} :
    IsEAEquivalent f g ↔
      ∃ (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (a b : ι → ZMod 2) (ε : ZMod 2),
        ∀ x, g x = f (A x + a) + (dotProduct b x + ε) := Iff.rfl

/-- Matrix formulation of `BooleanFunction.IsEAEquivalent` via `Matrix.GeneralLinearGroup`. -/
theorem isEAEquivalent_iff_matrix [DecidableEq ι] {f g : (ι → ZMod 2) → ZMod 2} :
    IsEAEquivalent f g ↔
      ∃ (A : Matrix.GeneralLinearGroup ι (ZMod 2)) (a b : ι → ZMod 2) (ε : ZMod 2),
        ∀ x, g x = f (Matrix.vecMul x A.1 + a) + (dotProduct b x + ε) := by
  constructor
  · rintro ⟨A, a, b, ε, h⟩
    let M : Matrix ι ι (ZMod 2) := LinearMap.toMatrixAlgEquiv' A.toLinearMap
    let M_inv : Matrix ι ι (ZMod 2) := LinearMap.toMatrixAlgEquiv' A.symm.toLinearMap
    have hAA : A.toLinearMap * A.symm.toLinearMap = 1 := by ext x; simp
    have hAA' : A.symm.toLinearMap * A.toLinearMap = 1 := by ext x; simp
    have hMM : M * M_inv = 1 := by
      change LinearMap.toMatrixAlgEquiv' A.toLinearMap *
        LinearMap.toMatrixAlgEquiv' A.symm.toLinearMap = 1
      rw [← map_mul, hAA, map_one]
    have hMM' : M_inv * M = 1 := by
      change LinearMap.toMatrixAlgEquiv' A.symm.toLinearMap *
        LinearMap.toMatrixAlgEquiv' A.toLinearMap = 1
      rw [← map_mul, hAA', map_one]
    let A_mat : Matrix.GeneralLinearGroup ι (ZMod 2) := ⟨Mᵀ, M_invᵀ,
      by rw [← Matrix.transpose_mul, hMM', Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]⟩
    refine ⟨A_mat, a, b, ε, fun x ↦ ?_⟩
    rw [h x]
    have hx : Matrix.vecMul x A_mat.1 = A x := by
      change Matrix.vecMul x Mᵀ = A x
      rw [Matrix.vecMul_transpose, ← Matrix.toLinAlgEquiv'_apply,
        Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
      rfl
    rw [hx]
  · rintro ⟨A, a, b, ε, h⟩
    let A_lin : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
      { toFun := fun x ↦ Matrix.vecMul x A.1
        invFun := fun y ↦ Matrix.vecMul y A⁻¹.1
        map_add' := fun x y ↦ by ext i; simp [Matrix.vecMul, add_dotProduct]
        map_smul' := fun r x ↦ by ext i; simp [Matrix.vecMul, smul_dotProduct]
        left_inv := fun x ↦ by
          change Matrix.vecMul (Matrix.vecMul x A.1) A⁻¹.1 = x
          rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
        right_inv := fun y ↦ by
          change Matrix.vecMul (Matrix.vecMul y A⁻¹.1) A.1 = y
          rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one] }
    exact ⟨A_lin, a, b, ε, h⟩

/-- Extended affine equivalence is reflexive. -/
@[refl] theorem IsEAEquivalent.refl (f : (ι → ZMod 2) → ZMod 2) : IsEAEquivalent f f :=
  ⟨LinearEquiv.refl (ZMod 2) (ι → ZMod 2), 0, 0, 0, fun x ↦ by simp⟩

/-- Extended affine equivalence is symmetric. -/
@[symm] theorem IsEAEquivalent.symm {f g : (ι → ZMod 2) → ZMod 2} (h : IsEAEquivalent f g) :
    IsEAEquivalent g f := by
  classical
  rcases h with ⟨A, a, b, ε, hfg⟩
  let L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ dotProduct b (A.symm y)
      map_add' := fun x y ↦ by rw [map_add, dotProduct_add]
      map_smul' := fun r x ↦ by rw [map_smul, dotProduct_smul, smul_eq_mul]; rfl }
  let b' : ι → ZMod 2 := fun i ↦ L (Pi.single i 1)
  refine ⟨A.symm, A.symm a, b', dotProduct b (A.symm a) + ε, fun y ↦ ?_⟩
  have hy := hfg (A.symm y + A.symm a)
  have hAy : A (A.symm y + A.symm a) + a = y := by
    rw [map_add, A.apply_symm_apply, A.apply_symm_apply, add_assoc]
    have haa : a + a = 0 := funext fun i ↦ zmod2_add_self (a i)
    rw [haa, add_zero]
  rw [hAy] at hy
  have hlin : dotProduct b (A.symm y) = dotProduct b' y := linearMap_eq_dotProduct L y
  have hsum : dotProduct b (A.symm y + A.symm a) + ε =
      dotProduct b' y + (dotProduct b (A.symm a) + ε) := by
    rw [dotProduct_add, hlin, add_assoc]
  rw [hy, hsum, add_assoc]
  have hz : (dotProduct b' y + (dotProduct b (A.symm a) + ε)) +
      (dotProduct b' y + (dotProduct b (A.symm a) + ε)) = 0 :=
    zmod2_add_self _
  rw [hz, add_zero]

/-- Extended affine equivalence is transitive. -/
@[trans] theorem IsEAEquivalent.trans {f g h : (ι → ZMod 2) → ZMod 2}
    (h₁ : IsEAEquivalent f g) (h₂ : IsEAEquivalent g h) : IsEAEquivalent f h := by
  classical
  rcases h₁ with ⟨A₁, a₁, b₁, ε₁, hfg⟩
  rcases h₂ with ⟨A₂, a₂, b₂, ε₂, hgh⟩
  let L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ dotProduct b₁ (A₂ x)
      map_add' := fun x y ↦ by rw [map_add, dotProduct_add]
      map_smul' := fun r x ↦ by rw [map_smul, dotProduct_smul, smul_eq_mul]; rfl }
  let b' : ι → ZMod 2 := fun i ↦ L (Pi.single i 1)
  refine ⟨A₂.trans A₁, A₁ a₂ + a₁, b' + b₂, dotProduct b₁ a₂ + ε₁ + ε₂, fun x ↦ ?_⟩
  rw [hgh x, hfg (A₂ x + a₂)]
  have hA : A₁ (A₂ x + a₂) + a₁ = (A₂.trans A₁) x + (A₁ a₂ + a₁) := by
    rw [map_add, LinearEquiv.trans_apply, add_assoc]
  have hlin : dotProduct b₁ (A₂ x) = dotProduct b' x := linearMap_eq_dotProduct L x
  rw [hA, dotProduct_add, hlin, add_dotProduct]
  ring

/-- EA-equivalent Boolean functions satisfy `algDegree f ≤ d ↔ algDegree g ≤ d` for `1 ≤ d`. -/
theorem IsEAEquivalent.algDegree_le_iff [DecidableEq ι] {f g : (ι → ZMod 2) → ZMod 2}
    (h : IsEAEquivalent f g) {d : ℕ} (hd : 1 ≤ d) : algDegree f ≤ d ↔ algDegree g ≤ d := by
  have fwd : ∀ ⦃u v : (ι → ZMod 2) → ZMod 2⦄, IsEAEquivalent u v →
      algDegree u ≤ d → algDegree v ≤ d := by
    rintro u v ⟨A, a, b, ε, huv⟩ hu
    have hv : v = (fun x ↦ u (A x + a)) + (fun x ↦ dotProduct b x + ε) := funext huv
    rw [hv]
    exact (algDegree_add_le _ _).trans (max_le
      ((algDegree_comp_linear_add_le u A.toLinearMap a).trans hu)
      ((algDegree_dotProduct_add_const_le_one b ε).trans hd))
  exact ⟨fwd h, fwd h.symm⟩

/-- EA-equivalent Boolean functions with algebraic degree at least `2` have equal algebraic
degree. -/
theorem IsEAEquivalent.algDegree_eq [DecidableEq ι] {f g : (ι → ZMod 2) → ZMod 2}
    (h : IsEAEquivalent f g) (hf : 2 ≤ algDegree f) : algDegree g = algDegree f := by
  have hg2 : 2 ≤ algDegree g := by
    by_contra hlt
    have hg1 : algDegree g ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    have hf1 : algDegree f ≤ 1 := (h.algDegree_le_iff le_rfl).mpr hg1
    omega
  exact le_antisymm ((h.algDegree_le_iff (by omega)).mp le_rfl)
    ((h.algDegree_le_iff (by omega)).mpr le_rfl)

end EAEquivalence

/-! ### 4. Walsh--Hadamard Transform, Bent Functions, Duals, and Dillon's Theorem -/

section WalshAndBent

variable {ι : Type*}

/-- Sign character `(-1)^z ∈ ℤ` of `z : ZMod 2`. -/
def zmod2Sign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- Definitional unfolding of `zmod2Sign`. -/
lemma zmod2Sign_def (z : ZMod 2) : zmod2Sign z = if z = 0 then 1 else -1 := rfl

/-- `zmod2Sign 0 = 1`. -/
@[simp, grind =] lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

/-- `zmod2Sign 1 = -1`. -/
@[simp, grind =] lemma zmod2Sign_one : zmod2Sign 1 = -1 := rfl

/-- `zmod2Sign` converts addition in `ZMod 2` into integer multiplication. -/
@[simp, grind =] lemma zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Squaring `zmod2Sign a` gives `1`. -/
@[simp, grind =] lemma zmod2Sign_mul_self (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  fin_cases a <;> decide

/-- `zmod2Sign a` is nonzero. -/
lemma zmod2Sign_ne_zero (a : ZMod 2) : zmod2Sign a ≠ 0 := by
  fin_cases a <;> decide

/-- `zmod2Sign` is injective. -/
lemma zmod2Sign_injective : Function.Injective zmod2Sign := fun a b h ↦ by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp_all [zmod2Sign]

/-- Orthogonality sum of linear characters over `ι → ZMod 2`. -/
theorem sum_zmod2Sign_dotProduct [Fintype ι] (v : ι → ZMod 2) :
    (by classical exact ∑ x : ι → ZMod 2, zmod2Sign (dotProduct v x)) =
      if v = 0 then (2 : ℤ) ^ Fintype.card ι else 0 := by
  classical
  split_ifs with hv
  · subst hv
    simp [ZMod.card]
  · have hne : ∃ i : ι, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i, hi⟩ := hne
    have hi1 : v i = 1 := (zmod2_eq_zero_or_one (v i)).resolve_left hi
    let e : (ι → ZMod 2) ≃ (ι → ZMod 2) := Equiv.addRight (Pi.single i 1)
    have he : ∑ x : ι → ZMod 2, zmod2Sign (dotProduct v (e x)) =
        ∑ x : ι → ZMod 2, zmod2Sign (dotProduct v x) :=
      Equiv.sum_comp e (fun x ↦ zmod2Sign (dotProduct v x))
    have hneg : ∑ x : ι → ZMod 2, zmod2Sign (dotProduct v (e x)) =
        - ∑ x : ι → ZMod 2, zmod2Sign (dotProduct v x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change zmod2Sign (dotProduct v (x + Pi.single i 1)) = - zmod2Sign (dotProduct v x)
      rw [dotProduct_add, dotProduct_single, mul_one, hi1, zmod2Sign_add, zmod2Sign_one,
        mul_neg_one]
    omega

variable [Fintype ι]

/-- Integer-valued Walsh--Hadamard transform of `f : (ι → ZMod 2) → ZMod 2` at `ω`. -/
noncomputable def walshHadamard (f : (ι → ZMod 2) → ZMod 2) (ω : ι → ZMod 2) : ℤ := by
  classical exact ∑ x : ι → ZMod 2, zmod2Sign (f x + dotProduct ω x)

/-- Definitional unfolding of `walshHadamard`. -/
lemma walshHadamard_def (f : (ι → ZMod 2) → ZMod 2) (ω : ι → ZMod 2) :
    walshHadamard f ω =
      (by classical exact ∑ x : ι → ZMod 2, zmod2Sign (f x + dotProduct ω x)) := rfl

/-- A Boolean function `f : (ι → ZMod 2) → ZMod 2` is *bent* at half-dimension `m` if
`Fintype.card ι = 2 * m` and `walshHadamard f ω ∈ {2^m, -2^m}` for every `ω`. -/
def IsBentAt (m : ℕ) (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  Fintype.card ι = 2 * m ∧
    ∀ ω : ι → ZMod 2, walshHadamard f ω = (2 : ℤ) ^ m ∨ walshHadamard f ω = -((2 : ℤ) ^ m)

/-- Definitional unfolding of `IsBentAt`. -/
lemma isBentAt_def (m : ℕ) (f : (ι → ZMod 2) → ZMod 2) :
    IsBentAt m f = (Fintype.card ι = 2 * m ∧
      ∀ ω : ι → ZMod 2, walshHadamard f ω = (2 : ℤ) ^ m ∨ walshHadamard f ω = -((2 : ℤ) ^ m)) :=
  rfl

/-- Logical characterization of `IsBentAt`. -/
@[simp, grind =] lemma isBentAt_iff {m : ℕ} {f : (ι → ZMod 2) → ZMod 2} :
    IsBentAt m f ↔ Fintype.card ι = 2 * m ∧
      ∀ ω : ι → ZMod 2, walshHadamard f ω = (2 : ℤ) ^ m ∨ walshHadamard f ω = -((2 : ℤ) ^ m) :=
  Iff.rfl

/-- Constant Boolean functions are not bent when `1 ≤ m`. -/
theorem not_isBentAt_const {m : ℕ} (hm : 1 ≤ m) (c : ZMod 2) :
    ¬ IsBentAt m (fun _ : ι → ZMod 2 ↦ c) := by
  classical
  rintro ⟨hcard, hbent⟩
  have h0 := hbent 0
  rw [walshHadamard_def] at h0
  simp only [zero_dotProduct, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    ZMod.card, Finset.prod_const, nsmul_eq_mul, hcard] at h0
  have hpos : (0 : ℤ) < (2 : ℤ) ^ m := pow_pos (by norm_num) m
  have hpow : ((2 : ℤ) ^ m) < (2 : ℤ) ^ (2 * m) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hsign : zmod2Sign c = 1 ∨ zmod2Sign c = -1 := by
    fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hsign with hc | hc <;> rcases h0 with h0 | h0 <;> rw [hc] at h0 <;> push_cast at h0 <;>
    linarith

/-- Extended affine equivalence preserves `IsBentAt`. -/
theorem IsEAEquivalent.isBentAt_iff {m : ℕ} {f g : (ι → ZMod 2) → ZMod 2}
    (h : IsEAEquivalent f g) : IsBentAt m f ↔ IsBentAt m g := by
  classical
  have fwd : ∀ ⦃u v : (ι → ZMod 2) → ZMod 2⦄,
      IsEAEquivalent u v → IsBentAt m u → IsBentAt m v := by
    rintro u v ⟨A, a, b, ε, huv⟩ ⟨hcard, hu⟩
    refine ⟨hcard, fun ω ↦ ?_⟩
    let L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y ↦ dotProduct (b + ω) (A.symm y)
        map_add' := fun x y ↦ by rw [map_add, dotProduct_add]
        map_smul' := fun r x ↦ by rw [map_smul, dotProduct_smul, smul_eq_mul]; rfl }
    let ω' : ι → ZMod 2 := fun i ↦ L (Pi.single i 1)
    let c : ZMod 2 := ε + dotProduct (b + ω) (A.symm a)
    let e : (ι → ZMod 2) ≃ (ι → ZMod 2) := A.toEquiv.trans (Equiv.addRight a)
    have hsum : walshHadamard v ω = zmod2Sign c * walshHadamard u ω' := by
      rw [walshHadamard_def, walshHadamard_def]
      conv_rhs => rw [Finset.mul_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change zmod2Sign (v x + dotProduct ω x) =
        zmod2Sign c * zmod2Sign (u (A x + a) + dotProduct ω' (A x + a))
      rw [huv x, ← zmod2Sign_add]
      congr 1
      have hlin := linearMap_eq_dotProduct L (A x + a)
      change dotProduct (b + ω) (A.symm (A x + a)) = dotProduct ω' (A x + a) at hlin
      rw [map_add, A.symm_apply_apply, dotProduct_add] at hlin
      calc u (A x + a) + (dotProduct b x + ε) + dotProduct ω x
          = ε + (dotProduct (b + ω) (A.symm a) + dotProduct (b + ω) (A.symm a)) +
              (u (A x + a) + (dotProduct b x + dotProduct ω x)) := by
            rw [zmod2_add_self, add_zero]; ring
        _ = c + (u (A x + a) + (dotProduct (b + ω) x + dotProduct (b + ω) (A.symm a))) := by
            simp only [c, add_dotProduct]; ring
        _ = c + (u (A x + a) + dotProduct ω' (A x + a)) := by rw [hlin]
    rw [hsum]
    rcases zmod2_eq_zero_or_one c with hc | hc <;>
      rcases hu ω' with hω | hω <;> simp [hc, hω]
  exact ⟨fwd h, fwd h.symm⟩

/-- Walsh--Hadamard transform on product spaces `(ι → ZMod 2) × (ι → ZMod 2)`. -/
noncomputable def prodWalshHadamard (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2)
    (ω₁ ω₂ : ι → ZMod 2) : ℤ := by
  classical exact
    ∑ x : ι → ZMod 2, ∑ z : ι → ZMod 2, zmod2Sign (f (x, z) + dotProduct ω₁ x + dotProduct ω₂ z)

/-- Definitional unfolding of `prodWalshHadamard`. -/
lemma prodWalshHadamard_def (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2)
    (ω₁ ω₂ : ι → ZMod 2) :
    prodWalshHadamard f ω₁ ω₂ =
      (by
        classical exact
          ∑ x : ι → ZMod 2, ∑ z : ι → ZMod 2,
            zmod2Sign (f (x, z) + dotProduct ω₁ x + dotProduct ω₂ z)) := rfl

/-- Bentness predicate on product spaces `(ι → ZMod 2) × (ι → ZMod 2)`. -/
def IsProdBent (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) : Prop :=
  ∀ ω₁ ω₂ : ι → ZMod 2,
    prodWalshHadamard f ω₁ ω₂ = (2 : ℤ) ^ Fintype.card ι ∨
      prodWalshHadamard f ω₁ ω₂ = -((2 : ℤ) ^ Fintype.card ι)

/-- Definitional unfolding of `IsProdBent`. -/
lemma isProdBent_def (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) :
    IsProdBent f = ∀ ω₁ ω₂ : ι → ZMod 2,
      prodWalshHadamard f ω₁ ω₂ = (2 : ℤ) ^ Fintype.card ι ∨
        prodWalshHadamard f ω₁ ω₂ = -((2 : ℤ) ^ Fintype.card ι) := rfl

/-- Logical characterization of `IsProdBent`. -/
@[simp, grind =] lemma isProdBent_iff {f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2} :
    IsProdBent f ↔ ∀ ω₁ ω₂ : ι → ZMod 2,
      prodWalshHadamard f ω₁ ω₂ = (2 : ℤ) ^ Fintype.card ι ∨
        prodWalshHadamard f ω₁ ω₂ = -((2 : ℤ) ^ Fintype.card ι) := Iff.rfl

/-- Set-membership formulation of `IsProdBent`. -/
theorem isProdBent_iff_mem_pair {f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2} :
    IsProdBent f ↔ ∀ ω₁ ω₂ : ι → ZMod 2,
      prodWalshHadamard f ω₁ ω₂ ∈
        ({(2 : ℤ) ^ Fintype.card ι, -((2 : ℤ) ^ Fintype.card ι)} : Set ℤ) :=
  Iff.rfl

/-- Bridge relating `walshHadamard` on `ι ⊕ ι → ZMod 2` and `prodWalshHadamard` on
`(ι → ZMod 2) × (ι → ZMod 2)`. -/
theorem walshHadamard_comp_sumArrowEquivProdArrow
    (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) (ω : ι ⊕ ι → ZMod 2) :
    walshHadamard (f ∘ Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)) ω =
      prodWalshHadamard f
        (Equiv.sumArrowEquivProdArrow ι ι (ZMod 2) ω).1
        (Equiv.sumArrowEquivProdArrow ι ι (ZMod 2) ω).2 := by
  classical
  rw [walshHadamard_def, prodWalshHadamard_def, ← Fintype.sum_prod_type']
  convert Fintype.sum_equiv (M := ℤ) (Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)) _ _ fun x ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  rw [add_assoc]
  congr 1
  rw [dotProduct, Fintype.sum_sum_type, dotProduct, dotProduct]
  rfl

/-- Equivalence between `IsProdBent` and `IsBentAt (Fintype.card ι)` via
`Equiv.sumArrowEquivProdArrow`. -/
theorem isProdBent_iff_isBentAt (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) :
    IsProdBent f ↔ IsBentAt (Fintype.card ι) (f ∘ Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)) := by
  rw [isProdBent_iff, isBentAt_iff]
  have hcard : Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι := by
    rw [Fintype.card_sum, two_mul]
  refine ⟨fun h ↦ ⟨hcard, fun ω ↦ ?_⟩, fun ⟨_, h⟩ ω₁ ω₂ ↦ ?_⟩
  · rw [walshHadamard_comp_sumArrowEquivProdArrow]
    exact h _ _
  · have hω := h ((Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)).symm (ω₁, ω₂))
    rw [walshHadamard_comp_sumArrowEquivProdArrow, Equiv.apply_symm_apply] at hω
    exact hω

/-- Canonical dual Boolean function `f*` of a bent function `f`. -/
noncomputable def bentDual (m : ℕ) (f : (ι → ZMod 2) → ZMod 2) (ω : ι → ZMod 2) : ZMod 2 :=
  if walshHadamard f ω = (2 : ℤ) ^ m then 0 else 1

/-- Definitional unfolding of `bentDual`. -/
lemma bentDual_def (m : ℕ) (f : (ι → ZMod 2) → ZMod 2) (ω : ι → ZMod 2) :
    bentDual m f ω = if walshHadamard f ω = (2 : ℤ) ^ m then 0 else 1 := rfl

/-- Walsh--Hadamard transform recovery formula `W_f(ω) = 2^m (-1)^{f*(ω)}` for a bent function. -/
theorem walshHadamard_eq_two_pow_mul_zmod2Sign_bentDual {m : ℕ}
    {f : (ι → ZMod 2) → ZMod 2} (hf : IsBentAt m f) (ω : ι → ZMod 2) :
    walshHadamard f ω = (2 : ℤ) ^ m * zmod2Sign (bentDual m f ω) := by
  rw [bentDual_def]
  split_ifs with h
  · simp [h]
  · have hneg := (hf.2 ω).resolve_left h
    simp [hneg]

/-- Existence and uniqueness of the dual bent function `f*`. -/
theorem existsUnique_dual_of_isBentAt {m : ℕ} {f : (ι → ZMod 2) → ZMod 2} (hf : IsBentAt m f) :
    ∃! fDual : (ι → ZMod 2) → ZMod 2,
      ∀ ω : ι → ZMod 2, walshHadamard f ω = (2 : ℤ) ^ m * zmod2Sign (fDual ω) := by
  refine ⟨bentDual m f, walshHadamard_eq_two_pow_mul_zmod2Sign_bentDual hf, fun g hg ↦ ?_⟩
  ext ω
  apply zmod2Sign_injective
  have hpow : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  exact mul_left_cancel₀ hpow
    ((hg ω).symm.trans (walshHadamard_eq_two_pow_mul_zmod2Sign_bentDual hf ω))

/-- Canonical dual Boolean function on product spaces `(ι → ZMod 2) × (ι → ZMod 2)`. -/
noncomputable def prodBentDual (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2)
    (p : (ι → ZMod 2) × (ι → ZMod 2)) : ZMod 2 :=
  if prodWalshHadamard f p.1 p.2 = (2 : ℤ) ^ Fintype.card ι then 0 else 1

/-- Definitional unfolding of `prodBentDual`. -/
lemma prodBentDual_def (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2)
    (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    prodBentDual f p =
      if prodWalshHadamard f p.1 p.2 = (2 : ℤ) ^ Fintype.card ι then 0 else 1 := rfl

/-- Product-space Walsh--Hadamard dual recovery formula. -/
theorem prodWalshHadamard_eq_two_pow_mul_zmod2Sign_prodBentDual
    {f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2} (hf : IsProdBent f) (ω₁ ω₂ : ι → ZMod 2) :
    prodWalshHadamard f ω₁ ω₂ = (2 : ℤ) ^ Fintype.card ι * zmod2Sign (prodBentDual f (ω₁, ω₂)) := by
  rw [prodBentDual_def]
  split_ifs with h
  · simp [h]
  · have hneg := (hf ω₁ ω₂).resolve_left h
    simp [hneg]

/-- Existence and uniqueness of the product-space dual bent function. -/
theorem existsUnique_prodDual_of_isProdBent
    {f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2} (hf : IsProdBent f) :
    ∃! fDual : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2,
      ∀ ω₁ ω₂ : ι → ZMod 2,
        prodWalshHadamard f ω₁ ω₂ = (2 : ℤ) ^ Fintype.card ι * zmod2Sign (fDual (ω₁, ω₂)) := by
  refine ⟨prodBentDual f, prodWalshHadamard_eq_two_pow_mul_zmod2Sign_prodBentDual hf, fun g hg ↦ ?_⟩
  ext ⟨ω₁, ω₂⟩
  apply zmod2Sign_injective
  have hpow : (2 : ℤ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hpow
    ((hg ω₁ ω₂).symm.trans (prodWalshHadamard_eq_two_pow_mul_zmod2Sign_prodBentDual hf ω₁ ω₂))

/-- Explicit Walsh--Hadamard evaluation of `maioranaMcFarland π g` at `(ω₁, ω₂)` given `π x₀ = ω₂`.
-/
theorem prodWalshHadamard_maioranaMcFarland_of_eq
    {π : (ι → ZMod 2) → (ι → ZMod 2)} (hπ : Function.Bijective π)
    (g : (ι → ZMod 2) → ZMod 2) {ω₁ ω₂ x₀ : ι → ZMod 2} (hx₀ : π x₀ = ω₂) :
    prodWalshHadamard (maioranaMcFarland π g) ω₁ ω₂ =
      (2 : ℤ) ^ Fintype.card ι * zmod2Sign (g x₀ + dotProduct ω₁ x₀) := by
  classical
  rw [prodWalshHadamard_def]
  have hrewrite :
      (∑ x : ι → ZMod 2, ∑ z : ι → ZMod 2,
        zmod2Sign (maioranaMcFarland π g (x, z) + dotProduct ω₁ x + dotProduct ω₂ z)) =
        ∑ x : ι → ZMod 2, zmod2Sign (g x + dotProduct ω₁ x) *
          ∑ z : ι → ZMod 2, zmod2Sign (dotProduct (π x + ω₂) z) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [maioranaMcFarland_apply, ← zmod2Sign_add]
    congr 1
    rw [dotProduct_comm z (π x), add_dotProduct]
    ring
  rw [hrewrite]
  simp_rw [sum_zmod2Sign_dotProduct]
  refine (Finset.sum_eq_single x₀ (fun x _ hx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ x₀) h)).trans
    ?_
  · have hne : π x + ω₂ ≠ 0 := fun heq ↦ by
      have h1 : π x = -ω₂ := eq_neg_of_add_eq_zero_left heq
      have h2 : -ω₂ = ω₂ := funext fun i ↦ zmod2_neg_eq (ω₂ i)
      rw [h2, ← hx₀] at h1
      exact hx (hπ.injective h1)
    simp [hne]
  · have heq : π x₀ + ω₂ = 0 := by
      rw [hx₀]
      exact funext fun i ↦ zmod2_add_self (ω₂ i)
    simp [heq, mul_comm]

/-- Explicit Walsh--Hadamard evaluation of `maioranaMcFarland π g` via
`(Equiv.ofBijective π hπ).symm`. -/
theorem prodWalshHadamard_maioranaMcFarland
    {π : (ι → ZMod 2) → (ι → ZMod 2)} (hπ : Function.Bijective π)
    (g : (ι → ZMod 2) → ZMod 2) (ω₁ ω₂ : ι → ZMod 2) :
    prodWalshHadamard (maioranaMcFarland π g) ω₁ ω₂ =
      (2 : ℤ) ^ Fintype.card ι *
        zmod2Sign (g ((Equiv.ofBijective π hπ).symm ω₂) +
          dotProduct ω₁ ((Equiv.ofBijective π hπ).symm ω₂)) :=
  prodWalshHadamard_maioranaMcFarland_of_eq hπ g
    ((Equiv.ofBijective π hπ).apply_symm_apply ω₂)

/-- Dillon's Maiorana--McFarland bent theorem on product spaces: `maioranaMcFarland π g` is bent
whenever `π` is bijective. -/
theorem isProdBent_maioranaMcFarland {π : (ι → ZMod 2) → (ι → ZMod 2)}
    (hπ : Function.Bijective π) (g : (ι → ZMod 2) → ZMod 2) :
    IsProdBent (maioranaMcFarland π g) := by
  intro ω₁ ω₂
  rw [prodWalshHadamard_maioranaMcFarland hπ g ω₁ ω₂]
  set z := g ((Equiv.ofBijective π hπ).symm ω₂) + dotProduct ω₁ ((Equiv.ofBijective π hπ).symm ω₂)
  rcases zmod2_eq_zero_or_one z with hz | hz <;> simp [hz]

/-- Dillon's Maiorana--McFarland bent theorem in `IsBentAt` form on `ι ⊕ ι → ZMod 2`. -/
theorem isBentAt_maioranaMcFarland {π : (ι → ZMod 2) → (ι → ZMod 2)}
    (hπ : Function.Bijective π) (g : (ι → ZMod 2) → ZMod 2) :
    IsBentAt (Fintype.card ι)
      (maioranaMcFarland π g ∘ Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)) :=
  (isProdBent_iff_isBentAt _).mp (isProdBent_maioranaMcFarland hπ g)

/-- Every function in `IsMaioranaMcFarland` is bent (`IsProdBent`). -/
theorem isProdBent_of_isMaioranaMcFarland {f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2}
    (hf : IsMaioranaMcFarland f) : IsProdBent f := by
  rcases hf with ⟨π, g, hπ, rfl⟩
  exact isProdBent_maioranaMcFarland hπ g

/-- Explicit Walsh--Hadamard evaluation of `canonicalMM g` at `(ω₁, ω₂)`. -/
theorem prodWalshHadamard_canonicalMM (g : (ι → ZMod 2) → ZMod 2) (ω₁ ω₂ : ι → ZMod 2) :
    prodWalshHadamard (canonicalMM g) ω₁ ω₂ =
      (2 : ℤ) ^ Fintype.card ι * zmod2Sign (g ω₁ + dotProduct ω₂ ω₁) := by
  classical
  rw [prodWalshHadamard_def, Finset.sum_comm]
  have hrewrite :
      (∑ y : ι → ZMod 2, ∑ x : ι → ZMod 2,
        zmod2Sign (canonicalMM g (x, y) + dotProduct ω₁ x + dotProduct ω₂ y)) =
        ∑ y : ι → ZMod 2, zmod2Sign (g y + dotProduct ω₂ y) *
          ∑ x : ι → ZMod 2, zmod2Sign (dotProduct (y + ω₁) x) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [canonicalMM_apply, ← zmod2Sign_add]
    congr 1
    rw [dotProduct_comm x y, add_dotProduct]
    ring
  rw [hrewrite]
  simp_rw [sum_zmod2Sign_dotProduct]
  refine (Finset.sum_eq_single ω₁ (fun y _ hy ↦ ?_) (fun h ↦ absurd (Finset.mem_univ ω₁) h)).trans
    ?_
  · have hne : y + ω₁ ≠ 0 := fun heq ↦ by
      have h1 : y = -ω₁ := eq_neg_of_add_eq_zero_left heq
      have h2 : -ω₁ = ω₁ := funext fun i ↦ zmod2_neg_eq (ω₁ i)
      exact hy (h2 ▸ h1)
    simp [hne]
  · have heq : ω₁ + ω₁ = 0 := funext fun i ↦ zmod2_add_self (ω₁ i)
    simp [heq, mul_comm]

/-- Every canonical Maiorana--McFarland function `canonicalMM g` is bent (`IsProdBent`). -/
theorem isProdBent_canonicalMM (g : (ι → ZMod 2) → ZMod 2) : IsProdBent (canonicalMM g) := by
  intro ω₁ ω₂
  rw [prodWalshHadamard_canonicalMM g ω₁ ω₂]
  rcases zmod2_eq_zero_or_one (g ω₁ + dotProduct ω₂ ω₁) with hz | hz <;> simp [hz]

/-- Every canonical Maiorana--McFarland function `canonicalMM g` is bent (`IsBentAt`). -/
theorem isBentAt_canonicalMM (g : (ι → ZMod 2) → ZMod 2) :
    IsBentAt (Fintype.card ι) (canonicalMM g ∘ Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)) :=
  (isProdBent_iff_isBentAt _).mp (isProdBent_canonicalMM g)

end WalshAndBent

end Papers.arxiv_2609_13968
