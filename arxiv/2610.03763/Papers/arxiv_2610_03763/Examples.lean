module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.ExtensionReduction
public import Papers.arxiv_2610_03763.Exceptional
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

/-!
# Sharpness Examples, Nonabelian Realization, and Dihedral Obstruction

This module formalizes the concrete group constructions, sharpness witnesses, and non-normal
obstructions accompanying the main theorems on arc-disjoint Hamiltonian paths in two-generator
Cayley digraphs:

1. **Single-free-coset sharpness (`(q, g, r, t) = (12, 9, 1, 4)`)**:
   an abelian group of order `108` where leaving zero or one nonterminal coset free fails every
   terminal completion (`4, 5 ∈ exceptionalSet 12 5`), whereas leaving cosets `{1, 2}` free
   succeeds with cuts `(1, 2)`, endpoint pairs `(13, 0)` and `(12, 1)`, and unused arcs
   `{(0, 12), (1, 13)}` under the numbering `12 * j + z`.
2. **Nonabelian prescribed-extension example (`(q, g, r, t) = (84, 21, 37, 28)`)**:
   a nonabelian metacyclic group of order `1764` where `E₀` and `insert 3 E₀` have exceptional
   return residues `76, 77 ∈ exceptionalSet 84 77` and admit no prescribed extension, while
   `insert 18 (insert 3 E₀)` has return residue `78 ∉ exceptionalSet 84 77` and extends via cuts
   `(1, 2)`.
3. **Beyond normal difference subgroups (`DihedralGroup 4`)**:
   for `a = r 1` and `b = sr 0` in the nilpotent group `DihedralGroup 4`, the difference subgroup
   `⟨a * b⟩` is not normal; the Cayley digraph admits an explicit Hamiltonian path (`a^3 b a^3`)
   but no two arc-disjoint Hamiltonian paths, whereas the generating pair `(b, a * b)` has normal
   difference subgroup `⟨a⟩` and admits two arc-disjoint Hamiltonian paths.

## Main declarations

* `Papers.arxiv_2610_03763.SharpnessGroup`, `Papers.arxiv_2610_03763.sharpnessA`,
  `Papers.arxiv_2610_03763.sharpnessB`, `Papers.arxiv_2610_03763.sharpnessVertexNum`
* `Papers.arxiv_2610_03763.not_hasPrescribedExtension_sharpness_empty`,
  `Papers.arxiv_2610_03763.not_hasPrescribedExtension_sharpness_singleton`,
  `Papers.arxiv_2610_03763.exists_prescribedCosetExtension_sharpness_endpoints_and_unused_arcs`,
  `Papers.arxiv_2610_03763.hasPrescribedExtension_sharpness_pair`
* `Papers.arxiv_2610_03763.NonabelianExampleGroup`, `Papers.arxiv_2610_03763.nonabelianA`,
  `Papers.arxiv_2610_03763.nonabelianB`, `Papers.arxiv_2610_03763.exampleE₀`,
  `Papers.arxiv_2610_03763.exampleE₀_def`
* `Papers.arxiv_2610_03763.not_hasPrescribedExtension_nonabelian_base`,
  `Papers.arxiv_2610_03763.not_hasPrescribedExtension_nonabelian_insert_three`,
  `Papers.arxiv_2610_03763.hasPrescribedExtension_nonabelian_insert_pair`
* `Papers.arxiv_2610_03763.d8A`, `Papers.arxiv_2610_03763.d8B`,
  `Papers.arxiv_2610_03763.d8HamiltonPath`, `Papers.arxiv_2610_03763.d8ContrastB`,
  `Papers.arxiv_2610_03763.isSpanningDirectedPath_d8HamiltonPath`,
  `Papers.arxiv_2610_03763.not_hasTwoArcDisjointHamiltonPaths_d8`,
  `Papers.arxiv_2610_03763.exists_nilpotent_group_hamiltonPath_not_two_arcDisjoint`,
  `Papers.arxiv_2610_03763.hasTwoArcDisjointHamiltonPaths_d8_contrast`

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{thm:extension}` sharpness proof and Section `\label{sec:examples}` (`(12, 9, 1, 4)`):
  `SharpnessGroup`, `not_hasPrescribedExtension_sharpness_empty`,
  `not_hasPrescribedExtension_sharpness_singleton`, `hasPrescribedExtension_sharpness_pair`,
  `exists_prescribedCosetExtension_sharpness_endpoints_and_unused_arcs`.
* Section `\label{sec:examples}` nonabelian order-`1764` example (`(84, 21, 37, 28)`):
  `NonabelianExampleGroup`, `exampleE₀`, `not_hasPrescribedExtension_nonabelian_base`,
  `not_hasPrescribedExtension_nonabelian_insert_three`,
  `hasPrescribedExtension_nonabelian_insert_pair`.
* Section `\label{sec:examples}` (`DihedralGroup 4` non-normal obstruction and contrast pair):
  `d8A`, `d8B`, `not_normal_diffSubgroup_d8`, `isSpanningDirectedPath_d8HamiltonPath`,
  `not_hasTwoArcDisjointHamiltonPaths_d8`,
  `exists_nilpotent_group_hamiltonPath_not_two_arcDisjoint`,
  `normal_diffSubgroup_d8_contrast`, `hasTwoArcDisjointHamiltonPaths_d8_contrast`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Single-Free-Coset Sharpness Example `(12, 9, 1, 4)` -/

section SharpnessExample

private lemma idxOf_lt_of_mem_pathArcSet {V : Type*} [DecidableEq V] {P : List V}
    (hnd : P.Nodup) {x y : V} (hxy : (x, y) ∈ pathArcSet P) :
    P.idxOf x < P.idxOf y := by
  obtain ⟨k, hk, rfl, rfl⟩ := mem_pathArcSet_iff_exists_getElem.mp hxy
  rw [List.Nodup.idxOf_getElem hnd k (Nat.lt_of_succ_lt hk),
    List.Nodup.idxOf_getElem hnd (k + 1) hk]
  omega

private lemma cutSpectrum_eq_of_val_eq {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hm : m₁ = m₂)
    {x : ZMod m₁} (y : ZMod m₂) (hxy : x.val = y.val) :
    cutSpectrum m₁ x = cutSpectrum m₂ y := by
  subst hm
  rw [ZMod.val_injective m₁ hxy]

private lemma val_sub_eq_of_val_eq {m₁ m₂ : ℕ} [NeZero m₂] (hm : m₁ = m₂)
    {x₁ y₁ : ZMod m₁} (x₂ y₂ : ZMod m₂) (hx : x₁.val = x₂.val) (hy : y₁.val = y₂.val) :
    (x₁ - y₁).val = (x₂ - y₂).val := by
  subst hm
  rw [ZMod.val_injective m₁ hx, ZMod.val_injective m₁ hy]

private lemma stateB_val_congr {q₁ q₂ : ℕ} [NeZero q₂] (hq : q₁ = q₂)
    {g₁ g₂ : ℕ} (hg : g₁ = g₂) {r₁ t₁ : ZMod q₁} (r₂ t₂ : ZMod q₂)
    (hr : r₁.val = r₂.val) (ht : t₁.val = t₂.val) :
    (stateB q₁ g₁ r₁ t₁).val = (stateB q₂ g₂ r₂ t₂).val := by
  subst hq hg
  rw [ZMod.val_injective q₁ hr, ZMod.val_injective q₁ ht]

private lemma returnResidue_val_congr {q₁ q₂ : ℕ} [NeZero q₂] (hq : q₁ = q₂)
    {r₁ t₁ : ZMod q₁} (r₂ t₂ : ZMod q₂) (hr : r₁.val = r₂.val) (ht : t₁.val = t₂.val)
    (E : Finset ℕ) :
    (returnResidue q₁ r₁ t₁ E).val = (returnResidue q₂ r₂ t₂ E).val := by
  subst hq
  rw [ZMod.val_injective q₁ hr, ZMod.val_injective q₁ ht]

/-- Concrete abelian group of order `108` realizing the sharpness parameters
`(q, g, r, t) = (12, 9, 1, 4)`. -/
abbrev SharpnessGroup : Type :=
  CyclicExtension 12 9 (1 : ZMod 12) (4 : ZMod 12) (by decide) (by decide)

/-- First generator `a` of `SharpnessGroup`. -/
def sharpnessA : SharpnessGroup :=
  CyclicExtension.genA 12 9 (1 : ZMod 12) (4 : ZMod 12) (by decide) (by decide)

/-- Definitional unfolding of `sharpnessA`. -/
lemma sharpnessA_def :
    sharpnessA = CyclicExtension.genA 12 9 (1 : ZMod 12) (4 : ZMod 12) (by decide) (by decide) :=
  by rfl

/-- Second generator `b` of `SharpnessGroup`. -/
def sharpnessB : SharpnessGroup :=
  CyclicExtension.genB 12 9 (1 : ZMod 12) (4 : ZMod 12) (by decide) (by decide)

/-- Definitional unfolding of `sharpnessB`. -/
lemma sharpnessB_def :
    sharpnessB = CyclicExtension.genB 12 9 (1 : ZMod 12) (4 : ZMod 12) (by decide) (by decide) :=
  by rfl

/-- Vertex numbering `12 * x.j.val + x.z.val` (`q * j + z`) on `SharpnessGroup`. -/
def sharpnessVertexNum (x : SharpnessGroup) : ℕ :=
  12 * x.j.val + x.z.val

/-- Definitional unfolding of `sharpnessVertexNum`. -/
lemma sharpnessVertexNum_def (x : SharpnessGroup) :
    sharpnessVertexNum x = 12 * x.j.val + x.z.val := by rfl

/-- Multiplication in `SharpnessGroup` is commutative because `r = 1`. -/
theorem sharpnessGroup_mul_comm (x y : SharpnessGroup) : x * y = y * x := by
  ext
  · simp [CyclicExtension.mul_z, add_comm]
  · simp [CyclicExtension.mul_j, add_comm]

/-- Commutative group structure on `SharpnessGroup`. -/
instance instCommGroupSharpnessGroup : CommGroup SharpnessGroup :=
  { (inferInstance : Group SharpnessGroup) with
    mul_comm := sharpnessGroup_mul_comm }

/-- `SharpnessGroup` has cardinality `108`. -/
theorem card_sharpnessGroup : Fintype.card SharpnessGroup = 108 := by
  rw [CyclicExtension.card_eq]

/-- Basic generator and normal-difference-subgroup parameters for `(sharpnessA, sharpnessB)`. -/
theorem sharpness_generators_and_params :
    sharpnessA ≠ sharpnessB ∧
    sharpnessA ≠ 1 ∧
    sharpnessB ≠ 1 ∧
    Subgroup.closure {sharpnessA, sharpnessB} = ⊤ ∧
    orderOf (sharpnessB * sharpnessA⁻¹) = 12 ∧
    (diffSubgroup sharpnessA sharpnessB).index = 9 ∧
    (coordR sharpnessA sharpnessB).val = 1 ∧
    (coordT sharpnessA sharpnessB).val = 4 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · exact CyclicExtension.closure_genA_genB_eq_top
  · exact CyclicExtension.orderOf_diff_genA_genB
  · exact CyclicExtension.index_diffSubgroup_genA_genB
  · exact CyclicExtension.coordR_val_genA_genB
  · exact CyclicExtension.coordT_val_genA_genB

private lemma sharpness_coordR_val : (coordR sharpnessA sharpnessB).val = 1 :=
  CyclicExtension.coordR_val_genA_genB

private lemma sharpness_coordT_val : (coordT sharpnessA sharpnessB).val = 4 :=
  CyclicExtension.coordT_val_genA_genB

private lemma sharpness_orderOf : orderOf (sharpnessB * sharpnessA⁻¹) = 12 :=
  CyclicExtension.orderOf_diff_genA_genB

private lemma sharpness_index : (diffSubgroup sharpnessA sharpnessB).index = 9 :=
  CyclicExtension.index_diffSubgroup_genA_genB

private lemma sharpness_hab : sharpnessA ≠ sharpnessB := by decide

private lemma sharpness_hgen : Subgroup.closure {sharpnessA, sharpnessB} = ⊤ :=
  CyclicExtension.closure_genA_genB_eq_top

private lemma sharpness_hg : 2 ≤ (diffSubgroup sharpnessA sharpnessB).index := by
  rw [sharpness_index]; decide

/-- Return state and return residues for `∅`, `{i}`, and `{1, 2}` in `SharpnessGroup`, together
with their membership in `exceptionalSet 12 5`. -/
theorem sharpness_stateB_and_returnResidues :
    (stateB (orderOf (sharpnessB * sharpnessA⁻¹)) (diffSubgroup sharpnessA sharpnessB).index
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB)).val = 5 ∧
    (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) ∅).val = 4 ∧
    (∀ i : ℕ, (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) {i}).val = 5) ∧
    (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) {1, 2}).val = 6 ∧
    (4 : ZMod 12) ∈ exceptionalSet 12 5 ∧
    (5 : ZMod 12) ∈ exceptionalSet 12 5 ∧
    (6 : ZMod 12) ∉ exceptionalSet 12 5 := by
  have hcongr : ∀ E : Finset ℕ,
      (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) E).val =
      (returnResidue 12 (1 : ZMod 12) (4 : ZMod 12) E).val :=
    returnResidue_val_congr sharpness_orderOf (1 : ZMod 12) (4 : ZMod 12)
      sharpness_coordR_val sharpness_coordT_val
  have hB : (stateB (orderOf (sharpnessB * sharpnessA⁻¹))
      (diffSubgroup sharpnessA sharpnessB).index
      (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB)).val = 5 := by
    rw [stateB_val_congr sharpness_orderOf sharpness_index (1 : ZMod 12) (4 : ZMod 12)
      sharpness_coordR_val sharpness_coordT_val]
    decide
  refine ⟨hB, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · rw [hcongr ∅]; decide
  · intro i
    rw [hcongr {i}, returnResidue_def, Finset.sum_singleton, one_pow]
    decide
  · rw [hcongr {1, 2}]; decide

/-- Prescribing `a` on all nonterminal cosets (`E = ∅`) admits no terminal completion in
`SharpnessGroup`. -/
theorem not_hasPrescribedExtension_sharpness_empty :
    ¬ HasPrescribedExtension sharpnessA sharpnessB ∅ := by
  rw [hasPrescribedExtension_iff_setDist_le_one sharpness_hab sharpness_hgen sharpness_hg,
    Finset.empty_inter]
  obtain ⟨hB, hu0, _, _, _, _, _⟩ := sharpness_stateB_and_returnResidues
  have h1 : cutSpectrum (orderOf (sharpnessB * sharpnessA⁻¹))
      (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) ∅) =
      cutSpectrum 12 (4 : ZMod 12) :=
    cutSpectrum_eq_of_val_eq sharpness_orderOf (4 : ZMod 12) hu0
  have h2 : cutSpectrum (orderOf (sharpnessB * sharpnessA⁻¹))
      (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
          (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) ∅ -
        stateB (orderOf (sharpnessB * sharpnessA⁻¹)) (diffSubgroup sharpnessA sharpnessB).index
          (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB)) =
      cutSpectrum 12 (-1 : ZMod 12) :=
    cutSpectrum_eq_of_val_eq sharpness_orderOf (-1 : ZMod 12)
      ((val_sub_eq_of_val_eq sharpness_orderOf (4 : ZMod 12) (5 : ZMod 12) hu0 hB).trans
        (by decide))
  rw [h1, h2, setDist_comm, setDist_cutSpectrum_neg_one]
  decide

/-- Leaving any single nonterminal coset `i ∈ Finset.Ico 1 9` free and prescribing `a` elsewhere
still fails in `SharpnessGroup`: `{i}` admits no terminal completion. -/
theorem not_hasPrescribedExtension_sharpness_singleton {i : ℕ} (hi : i ∈ Finset.Ico 1 9) :
    ¬ HasPrescribedExtension sharpnessA sharpnessB {i} := by
  rw [hasPrescribedExtension_iff_setDist_le_one sharpness_hab sharpness_hgen sharpness_hg]
  have hinter : ({i} : Finset ℕ) ∩ Finset.Ico 1 (diffSubgroup sharpnessA sharpnessB).index =
      {i} := by
    rw [sharpness_index, Finset.inter_eq_left, Finset.singleton_subset_iff]
    exact hi
  rw [hinter]
  obtain ⟨hB, _, hui, _, _, _, _⟩ := sharpness_stateB_and_returnResidues
  have h1 : cutSpectrum (orderOf (sharpnessB * sharpnessA⁻¹))
      (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) {i}) =
      cutSpectrum 12 (5 : ZMod 12) :=
    cutSpectrum_eq_of_val_eq sharpness_orderOf (5 : ZMod 12) (hui i)
  have h2 : cutSpectrum (orderOf (sharpnessB * sharpnessA⁻¹))
      (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
          (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB) {i} -
        stateB (orderOf (sharpnessB * sharpnessA⁻¹)) (diffSubgroup sharpnessA sharpnessB).index
          (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB)) =
      cutSpectrum 12 (0 : ZMod 12) :=
    cutSpectrum_eq_of_val_eq sharpness_orderOf (0 : ZMod 12)
      ((val_sub_eq_of_val_eq sharpness_orderOf (5 : ZMod 12) (5 : ZMod 12) (hui i) hB).trans
        (by decide))
  rw [h1, h2, setDist_comm, setDist_cutSpectrum_zero]
  decide

/-- Cut `1` lies in `cutSpectrum 12 6`, and cut `2` lies in `cutSpectrum 12 1`. -/
theorem cuts_mem_cutSpectrum_sharpness :
    1 ∈ cutSpectrum 12 (6 : ZMod 12) ∧ 2 ∈ cutSpectrum 12 (1 : ZMod 12) := by
  constructor
  · have hmem := min'_mem (cutSpectrum 12 (6 : ZMod 12)) (nonempty_cutSpectrum 12 (6 : ZMod 12))
    rwa [min_cutSpectrum, show Nat.gcd 12 ((6 : ZMod 12) + 1).val = 1 by decide] at hmem
  · have hmem := min'_mem (cutSpectrum 12 (1 : ZMod 12)) (nonempty_cutSpectrum 12 (1 : ZMod 12))
    rwa [min_cutSpectrum, show Nat.gcd 12 ((1 : ZMod 12) + 1).val = 2 by decide] at hmem

/-- `sharpnessVertexNum` maps `SharpnessGroup` injectively onto `Finset.range 108`. -/
theorem sharpnessVertexNum_bijection :
    Function.Injective sharpnessVertexNum ∧
    (Finset.univ : Finset SharpnessGroup).image sharpnessVertexNum = Finset.range 108 := by
  have hinj : Function.Injective sharpnessVertexNum := by
    intro x y hxy
    simp only [sharpnessVertexNum_def] at hxy
    have hxz : x.z.val < 12 := ZMod.val_lt x.z
    have hyz : y.z.val < 12 := ZMod.val_lt y.z
    have hj : x.j = y.j := Fin.ext (by omega)
    have hz : x.z = y.z := ZMod.val_injective 12 (by omega)
    exact CyclicExtension.ext hz hj
  refine ⟨hinj, Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_⟩
  · rcases Finset.mem_image.mp hn with ⟨x, _, rfl⟩
    rw [Finset.mem_range, sharpnessVertexNum_def]
    have hxz : x.z.val < 12 := ZMod.val_lt x.z
    have hxj : x.j.val < 9 := x.j.isLt
    omega
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_sharpnessGroup,
      Finset.card_range]

private lemma mem_pow_smul_sharpness (w : ZMod 12) {j : ℕ} (hj : j < 9) :
    (⟨w, ⟨j, hj⟩⟩ : SharpnessGroup) ∈
      sharpnessA ^ j • (diffSubgroup sharpnessA sharpnessB : Set SharpnessGroup) := by
  rw [Set.mem_smul_set]
  refine ⟨⟨w, ⟨0, by decide⟩⟩, ?_, ?_⟩
  · rw [SetLike.mem_coe, sharpnessA_def, sharpnessB_def,
      CyclicExtension.diffSubgroup_genA_genB_mem_iff]
  · change sharpnessA ^ j * ⟨w, ⟨0, by decide⟩⟩ = ⟨w, ⟨j, hj⟩⟩
    rw [sharpnessA_def, CyclicExtension.genA_pow_lt hj]
    ext
    · simp [CyclicExtension.mul_z, Nat.div_eq_of_lt hj]
    · simp [CyclicExtension.mul_j, Nat.mod_eq_of_lt hj]

private lemma sharpness_roundtrip_idx {P₀ P₁ : List SharpnessGroup}
    (hExt : PrescribedCosetExtension sharpnessA sharpnessB {1, 2} P₀ P₁) (w : ZMod 12) :
    P₀.idxOf (⟨w, ⟨1, by decide⟩⟩ : SharpnessGroup) <
      P₀.idxOf (⟨w + 6, ⟨0, by decide⟩⟩ : SharpnessGroup) ∧
    P₁.idxOf (⟨w, ⟨1, by decide⟩⟩ : SharpnessGroup) <
      P₁.idxOf (⟨w + 10, ⟨0, by decide⟩⟩ : SharpnessGroup) := by
  have hnd₀ := hExt.1.1.nodup
  have hnd₁ := hExt.1.2.1.nodup
  have hcos := hExt.2.2.2
  rw [sharpness_index] at hcos
  have hc1 := hcos 1 (by decide) (by decide) ⟨w, ⟨1, by decide⟩⟩
    (mem_pow_smul_sharpness w (by decide))
  have hc2_0 := hcos 2 (by decide) (by decide) ⟨w + 1, ⟨2, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 1) (by decide))
  have hc3_0 := hcos 3 (by decide) (by decide) ⟨w + 2, ⟨3, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 2) (by decide))
  have hc4_0 := hcos 4 (by decide) (by decide) ⟨w + 2, ⟨4, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 2) (by decide))
  have hc5_0 := hcos 5 (by decide) (by decide) ⟨w + 2, ⟨5, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 2) (by decide))
  have hc6_0 := hcos 6 (by decide) (by decide) ⟨w + 2, ⟨6, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 2) (by decide))
  have hc7_0 := hcos 7 (by decide) (by decide) ⟨w + 2, ⟨7, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 2) (by decide))
  have hc8_0 := hcos 8 (by decide) (by decide) ⟨w + 2, ⟨8, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 2) (by decide))
  have hc2_1 := hcos 2 (by decide) (by decide) ⟨w, ⟨2, by decide⟩⟩
    (mem_pow_smul_sharpness w (by decide))
  have hc3_1 := hcos 3 (by decide) (by decide) ⟨w, ⟨3, by decide⟩⟩
    (mem_pow_smul_sharpness w (by decide))
  have hc4_1 := hcos 4 (by decide) (by decide) ⟨w + 1, ⟨4, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 1) (by decide))
  have hc5_1 := hcos 5 (by decide) (by decide) ⟨w + 2, ⟨5, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 2) (by decide))
  have hc6_1 := hcos 6 (by decide) (by decide) ⟨w + 3, ⟨6, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 3) (by decide))
  have hc7_1 := hcos 7 (by decide) (by decide) ⟨w + 4, ⟨7, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 4) (by decide))
  have hc8_1 := hcos 8 (by decide) (by decide) ⟨w + 5, ⟨8, by decide⟩⟩
    (mem_pow_smul_sharpness (w + 5) (by decide))
  have hm1 : (1 : ℕ) ∈ ({1, 2} : Finset ℕ) := by decide
  have hm2 : (2 : ℕ) ∈ ({1, 2} : Finset ℕ) := by decide
  have hm3 : (3 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have hm4 : (4 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have hm5 : (5 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have hm6 : (6 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have hm7 : (7 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have hm8 : (8 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  simp only [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, ↓reduceIte]
    at hc1 hc2_0 hc3_0 hc4_0 hc5_0 hc6_0 hc7_0 hc8_0
  simp only [hm2, hm3, hm4, hm5, hm6, hm7, hm8, ↓reduceIte]
    at hc2_1 hc3_1 hc4_1 hc5_1 hc6_1 hc7_1 hc8_1
  have mul_eq : ∀ u : ZMod 12,
      (⟨u, ⟨1, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 1, ⟨2, by decide⟩⟩ ∧
      (⟨u, ⟨1, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u, ⟨2, by decide⟩⟩ ∧
      (⟨u + 1, ⟨2, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 2, ⟨3, by decide⟩⟩ ∧
      (⟨u, ⟨2, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u, ⟨3, by decide⟩⟩ ∧
      (⟨u + 2, ⟨3, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u + 2, ⟨4, by decide⟩⟩ ∧
      (⟨u, ⟨3, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 1, ⟨4, by decide⟩⟩ ∧
      (⟨u + 2, ⟨4, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u + 2, ⟨5, by decide⟩⟩ ∧
      (⟨u + 1, ⟨4, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 2, ⟨5, by decide⟩⟩ ∧
      (⟨u + 2, ⟨5, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u + 2, ⟨6, by decide⟩⟩ ∧
      (⟨u + 2, ⟨5, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 3, ⟨6, by decide⟩⟩ ∧
      (⟨u + 2, ⟨6, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u + 2, ⟨7, by decide⟩⟩ ∧
      (⟨u + 3, ⟨6, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 4, ⟨7, by decide⟩⟩ ∧
      (⟨u + 2, ⟨7, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u + 2, ⟨8, by decide⟩⟩ ∧
      (⟨u + 4, ⟨7, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 5, ⟨8, by decide⟩⟩ ∧
      (⟨u + 2, ⟨8, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u + 6, ⟨0, by decide⟩⟩ ∧
      (⟨u + 5, ⟨8, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 10, ⟨0, by decide⟩⟩ := by
    decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := mul_eq w
  rw [e1] at hc1; rw [e2] at hc1
  rw [e3] at hc2_0; rw [e4] at hc2_1
  rw [e5] at hc3_0; rw [e6] at hc3_1
  rw [e7] at hc4_0; rw [e8] at hc4_1
  rw [e9] at hc5_0; rw [e10] at hc5_1
  rw [e11] at hc6_0; rw [e12] at hc6_1
  rw [e13] at hc7_0; rw [e14] at hc7_1
  rw [e15] at hc8_0; rw [e16] at hc8_1
  have i0_1 := idxOf_lt_of_mem_pathArcSet hnd₀ hc1.1
  have i0_2 := idxOf_lt_of_mem_pathArcSet hnd₀ hc2_0.1
  have i0_3 := idxOf_lt_of_mem_pathArcSet hnd₀ hc3_0.1
  have i0_4 := idxOf_lt_of_mem_pathArcSet hnd₀ hc4_0.1
  have i0_5 := idxOf_lt_of_mem_pathArcSet hnd₀ hc5_0.1
  have i0_6 := idxOf_lt_of_mem_pathArcSet hnd₀ hc6_0.1
  have i0_7 := idxOf_lt_of_mem_pathArcSet hnd₀ hc7_0.1
  have i0_8 := idxOf_lt_of_mem_pathArcSet hnd₀ hc8_0.1
  have i1_1 := idxOf_lt_of_mem_pathArcSet hnd₁ hc1.2
  have i1_2 := idxOf_lt_of_mem_pathArcSet hnd₁ hc2_1.2
  have i1_3 := idxOf_lt_of_mem_pathArcSet hnd₁ hc3_1.2
  have i1_4 := idxOf_lt_of_mem_pathArcSet hnd₁ hc4_1.2
  have i1_5 := idxOf_lt_of_mem_pathArcSet hnd₁ hc5_1.2
  have i1_6 := idxOf_lt_of_mem_pathArcSet hnd₁ hc6_1.2
  have i1_7 := idxOf_lt_of_mem_pathArcSet hnd₁ hc7_1.2
  have i1_8 := idxOf_lt_of_mem_pathArcSet hnd₁ hc8_1.2
  exact ⟨by omega, by omega⟩

private lemma sharpness_step_idx {P₀ P₁ : List SharpnessGroup}
    (hExt : PrescribedCosetExtension sharpnessA sharpnessB {1, 2} P₀ P₁) (z : ZMod 12) :
    ((⟨z, ⟨0, by decide⟩⟩, ⟨z, ⟨0, by decide⟩⟩ * sharpnessA) ∈ pathArcSet P₀ →
      P₀.idxOf (⟨z, ⟨0, by decide⟩⟩ : SharpnessGroup) <
        P₀.idxOf (⟨z + 6, ⟨0, by decide⟩⟩ : SharpnessGroup)) ∧
    ((⟨z, ⟨0, by decide⟩⟩, ⟨z, ⟨0, by decide⟩⟩ * sharpnessB) ∈ pathArcSet P₀ →
      P₀.idxOf (⟨z, ⟨0, by decide⟩⟩ : SharpnessGroup) <
        P₀.idxOf (⟨z + 7, ⟨0, by decide⟩⟩ : SharpnessGroup)) ∧
    ((⟨z, ⟨0, by decide⟩⟩, ⟨z, ⟨0, by decide⟩⟩ * sharpnessA) ∈ pathArcSet P₁ →
      P₁.idxOf (⟨z, ⟨0, by decide⟩⟩ : SharpnessGroup) <
        P₁.idxOf (⟨z + 10, ⟨0, by decide⟩⟩ : SharpnessGroup)) := by
  have hm : ∀ u : ZMod 12,
      (⟨u, ⟨0, by decide⟩⟩ : SharpnessGroup) * sharpnessA = ⟨u, ⟨1, by decide⟩⟩ ∧
      (⟨u, ⟨0, by decide⟩⟩ : SharpnessGroup) * sharpnessB = ⟨u + 1, ⟨1, by decide⟩⟩ ∧
      (u + 1 + 6 : ZMod 12) = u + 7 := by decide
  obtain ⟨hma, hmb, hadd⟩ := hm z
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun ha1 ↦ ?_⟩
  · rw [hma] at ha
    have h1 := idxOf_lt_of_mem_pathArcSet hExt.1.1.nodup ha
    have h2 := (sharpness_roundtrip_idx hExt z).1
    omega
  · rw [hmb] at hb
    have h1 := idxOf_lt_of_mem_pathArcSet hExt.1.1.nodup hb
    have h2 := (sharpness_roundtrip_idx hExt (z + 1)).1
    rw [hadd] at h2
    omega
  · rw [hma] at ha1
    have h1 := idxOf_lt_of_mem_pathArcSet hExt.1.2.1.nodup ha1
    have h2 := (sharpness_roundtrip_idx hExt z).2
    omega

/-- Explicit endpoint pairs `(13, 0)` and `(12, 1)` and unused Cayley arcs `{(0, 12), (1, 13)}`
for the `{1, 2}` prescribed extension in `SharpnessGroup`. -/
theorem exists_prescribedCosetExtension_sharpness_endpoints_and_unused_arcs :
    ∃ (P₀ P₁ : List SharpnessGroup) (hne₀ : P₀ ≠ []) (hne₁ : P₁ ≠ []),
      PrescribedCosetExtension sharpnessA sharpnessB {1, 2} P₀ P₁ ∧
      (sharpnessVertexNum (P₀.head hne₀), sharpnessVertexNum (P₀.getLast hne₀)) = (13, 0) ∧
      (sharpnessVertexNum (P₁.head hne₁), sharpnessVertexNum (P₁.getLast hne₁)) = (12, 1) ∧
      Prod.map sharpnessVertexNum sharpnessVertexNum ''
        ({e : SharpnessGroup × SharpnessGroup |
            (Digraph.cayley SharpnessGroup {sharpnessA, sharpnessB}).Adj e.1 e.2} \
          (pathArcSet P₀ ∪ pathArcSet P₁)) = {(0, 12), (1, 13)} := by
  have : Fact (1 < 12) := ⟨by decide⟩
  have hinter : ({1, 2} : Finset ℕ) ∩ Finset.Ico 1 (diffSubgroup sharpnessA sharpnessB).index =
      {1, 2} := by
    rw [sharpness_index]; decide
  obtain ⟨hB, _, _, hu12, _, _, _⟩ := sharpness_stateB_and_returnResidues
  obtain ⟨hs12, hv12⟩ := cuts_mem_cutSpectrum_sharpness
  have hs : 1 ∈ cutSpectrum (orderOf (sharpnessB * sharpnessA⁻¹))
      (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
        (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB)
        (({1, 2} : Finset ℕ) ∩ Finset.Ico 1 (diffSubgroup sharpnessA sharpnessB).index)) := by
    rw [hinter, cutSpectrum_eq_of_val_eq sharpness_orderOf (6 : ZMod 12) (hu12.trans (by decide))]
    exact hs12
  have hv : 2 ∈ cutSpectrum (orderOf (sharpnessB * sharpnessA⁻¹))
      (returnResidue (orderOf (sharpnessB * sharpnessA⁻¹))
          (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB)
          (({1, 2} : Finset ℕ) ∩ Finset.Ico 1 (diffSubgroup sharpnessA sharpnessB).index) -
        stateB (orderOf (sharpnessB * sharpnessA⁻¹)) (diffSubgroup sharpnessA sharpnessB).index
          (coordR sharpnessA sharpnessB) (coordT sharpnessA sharpnessB)) := by
    have hsub := val_sub_eq_of_val_eq sharpness_orderOf (6 : ZMod 12) (5 : ZMod 12)
      (hu12.trans (by decide)) (hB.trans (by decide))
    rw [hinter, cutSpectrum_eq_of_val_eq sharpness_orderOf (1 : ZMod 12) (hsub.trans (by decide))]
    exact hv12
  obtain ⟨P₀, P₁, hExt, hlast₀, hlast₁⟩ :=
    exists_prescribedCosetExtension_of_cutSpectrum sharpness_hab sharpness_hgen sharpness_hg
      {1, 2} hs hv (by decide)
  have hP₀ := hExt.1.1
  have hP₁ := hExt.1.2.1
  have hdisj := hExt.1.2.2
  obtain ⟨s₀, hs₀1, hs₀q, ha₀, hb₀⟩ := arc_forcing_terminal_coset sharpness_hab hP₀
  rw [sharpness_orderOf] at hs₀q hb₀
  set η : SharpnessGroup := sharpnessB * sharpnessA⁻¹
  have hη : η = ⟨1, ⟨0, by decide⟩⟩ := by decide
  have hone : (1 : SharpnessGroup) = ⟨0, ⟨0, by decide⟩⟩ := by decide
  have hpow_η : ∀ k : ℕ, η ^ k = ⟨(k : ZMod 12), ⟨0, by decide⟩⟩ := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, ih, hη]
      ext
      · simp [CyclicExtension.mul_z]
      · simp [CyclicExtension.mul_j]
  have hlast₀_eq : P₀.getLast hP₀.ne_nil = 1 := by
    rw [List.getLast?_eq_some_getLast hP₀.ne_nil] at hlast₀
    exact Option.some.inj hlast₀
  have hval1 : (((1 : ℕ) : ZMod (orderOf (sharpnessB * sharpnessA⁻¹)))).val = 1 := by
    have : Fact (1 < orderOf (sharpnessB * sharpnessA⁻¹)) := ⟨by rw [sharpness_orderOf]; decide⟩
    rw [Nat.cast_one]
    exact ZMod.val_one (orderOf (sharpnessB * sharpnessA⁻¹))
  have hlast₁_eq : P₁.getLast hP₁.ne_nil = η := by
    rw [List.getLast?_eq_some_getLast hP₁.ne_nil] at hlast₁
    have hlast₁' := Option.some.inj hlast₁
    simpa only [show ¬ (2 < 1) by decide, ↓reduceIte, hval1, pow_one] using hlast₁'
  simp only [hlast₀_eq, one_mul] at ha₀ hb₀
  have ha₀_coord : ∀ k : ℕ, 1 ≤ k → k < s₀ →
      (⟨(k : ZMod 12), ⟨0, by decide⟩⟩,
        (⟨(k : ZMod 12), ⟨0, by decide⟩⟩ : SharpnessGroup) * sharpnessA) ∈ pathArcSet P₀ := by
    intro k hk1 hks
    have h := ha₀ k hk1 hks
    rwa [hpow_η k] at h
  have hb₀_coord : ∀ k : ℕ, s₀ ≤ k → k < 12 →
      (⟨(k : ZMod 12), ⟨0, by decide⟩⟩,
        (⟨(k : ZMod 12), ⟨0, by decide⟩⟩ : SharpnessGroup) * sharpnessB) ∈ pathArcSet P₀ := by
    intro k hks hk12
    have h := hb₀ k hks hk12
    rwa [hpow_η k] at h
  have hs₀_eq : s₀ = 1 := by
    by_contra hs₀_ne
    by_cases hs₀_mid : 3 ≤ s₀ ∧ s₀ ≤ 11
    · have hk1_ne : η ^ (s₀ - 1) ≠ P₁.getLast hP₁.ne_nil := by
        rw [hlast₁_eq, hpow_η, hη]
        intro hEq
        have hz : ((s₀ - 1 : ℕ) : ZMod 12).val = (1 : ZMod 12).val :=
          congrArg (fun x : SharpnessGroup ↦ x.z.val) hEq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at hz
        omega
      have hk2_ne : η ^ s₀ ≠ P₁.getLast hP₁.ne_nil := by
        rw [hlast₁_eq, hpow_η, hη]
        intro hEq
        have hz : ((s₀ : ℕ) : ZMod 12).val = (1 : ZMod 12).val :=
          congrArg (fun x : SharpnessGroup ↦ x.z.val) hEq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at hz
        omega
      have ha_k1 := ha₀ (s₀ - 1) (by omega) (by omega)
      have hb_k2 := hb₀ s₀ le_rfl (by omega)
      have hp1_b : (η ^ (s₀ - 1), η ^ (s₀ - 1) * sharpnessB) ∈ pathArcSet P₁ :=
        (mem_pathArcSet_cayley_pair_or hP₁ hk1_ne).resolve_left
          fun h ↦ Set.disjoint_left.mp hdisj ha_k1 h
      have hp1_a : (η ^ s₀, η ^ s₀ * sharpnessA) ∈ pathArcSet P₁ :=
        (mem_pathArcSet_cayley_pair_or hP₁ hk2_ne).resolve_right
          fun h ↦ Set.disjoint_left.mp hdisj hb_k2 h
      have htarget : η ^ (s₀ - 1) * sharpnessB = η ^ s₀ * sharpnessA := by
        have hrel : sharpnessB = η * sharpnessA := by decide
        rw [hrel, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [← htarget] at hp1_a
      have heq_src := eq_of_mem_pathArcSet_right hP₁.nodup hp1_b hp1_a
      have hz : ((s₀ - 1 : ℕ) : ZMod 12).val = ((s₀ : ℕ) : ZMod 12).val := by
        rw [hpow_η, hpow_η] at heq_src
        exact congrArg (fun x : SharpnessGroup ↦ x.z.val) heq_src
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hz
      omega
    · have hs₀_2_12 : s₀ = 2 ∨ s₀ = 12 := by omega
      rcases hs₀_2_12 with rfl | rfl
      · have h1 := (sharpness_step_idx hExt 1).1 (ha₀_coord 1 le_rfl (by decide))
        have h7 := (sharpness_step_idx hExt 7).2.1 (hb₀_coord 7 (by decide) (by decide))
        have h2 := (sharpness_step_idx hExt 2).2.1 (hb₀_coord 2 (by decide) (by decide))
        have h9 := (sharpness_step_idx hExt 9).2.1 (hb₀_coord 9 (by decide) (by decide))
        have h4 := (sharpness_step_idx hExt 4).2.1 (hb₀_coord 4 (by decide) (by decide))
        have h11 := (sharpness_step_idx hExt 11).2.1 (hb₀_coord 11 (by decide) (by decide))
        have h6 := (sharpness_step_idx hExt 6).2.1 (hb₀_coord 6 (by decide) (by decide))
        rw [show (1 + 6 : ZMod 12) = 7 by decide] at h1
        rw [show (7 + 7 : ZMod 12) = 2 by decide] at h7
        rw [show (2 + 7 : ZMod 12) = 9 by decide] at h2
        rw [show (9 + 7 : ZMod 12) = 4 by decide] at h9
        rw [show (4 + 7 : ZMod 12) = 11 by decide] at h4
        rw [show (11 + 7 : ZMod 12) = 6 by decide] at h11
        rw [show (6 + 7 : ZMod 12) = 1 by decide] at h6
        omega
      · have h2 := (sharpness_step_idx hExt 2).1 (ha₀_coord 2 (by decide) (by decide))
        have h8 := (sharpness_step_idx hExt 8).1 (ha₀_coord 8 (by decide) (by decide))
        rw [show (2 + 6 : ZMod 12) = 8 by decide] at h2
        rw [show (8 + 6 : ZMod 12) = 2 by decide] at h8
        omega
  subst hs₀_eq
  have hp1_a_at : ∀ k : ℕ, 2 ≤ k → k < 12 →
      (⟨(k : ZMod 12), ⟨0, by decide⟩⟩,
        (⟨(k : ZMod 12), ⟨0, by decide⟩⟩ : SharpnessGroup) * sharpnessA) ∈ pathArcSet P₁ := by
    intro k hk2 hk12
    have hne_last : (⟨(k : ZMod 12), ⟨0, by decide⟩⟩ : SharpnessGroup) ≠ P₁.getLast hP₁.ne_nil := by
      rw [hlast₁_eq, hη]
      intro hEq
      have hz : ((k : ZMod 12)).val = (1 : ZMod 12).val :=
        congrArg (fun x : SharpnessGroup ↦ x.z.val) hEq
      rw [ZMod.val_natCast_of_lt hk12, ZMod.val_one] at hz
      omega
    have hb_p0 := hb₀_coord k (by omega) hk12
    exact (mem_pathArcSet_cayley_pair_or hP₁ hne_last).resolve_right
      fun hb_p1 ↦ Set.disjoint_left.mp hdisj hb_p0 hb_p1
  have hp1_one_b : ((1 : SharpnessGroup), (1 : SharpnessGroup) * sharpnessB) ∈ pathArcSet P₁ := by
    have h1_ne : (1 : SharpnessGroup) ≠ P₁.getLast hP₁.ne_nil := by
      rw [hlast₁_eq, hη]; decide
    refine (mem_pathArcSet_cayley_pair_or hP₁ h1_ne).resolve_left fun ha_one ↦ ?_
    rw [hone] at ha_one
    have h0 := (sharpness_step_idx hExt 0).2.2 ha_one
    have h10 := (sharpness_step_idx hExt 10).2.2 (hp1_a_at 10 (by decide) (by decide))
    have h8 := (sharpness_step_idx hExt 8).2.2 (hp1_a_at 8 (by decide) (by decide))
    have h6 := (sharpness_step_idx hExt 6).2.2 (hp1_a_at 6 (by decide) (by decide))
    have h4 := (sharpness_step_idx hExt 4).2.2 (hp1_a_at 4 (by decide) (by decide))
    have h2 := (sharpness_step_idx hExt 2).2.2 (hp1_a_at 2 (by decide) (by decide))
    rw [show (0 + 10 : ZMod 12) = 10 by decide] at h0
    rw [show (10 + 10 : ZMod 12) = 8 by decide] at h10
    rw [show (8 + 10 : ZMod 12) = 6 by decide] at h8
    rw [show (6 + 10 : ZMod 12) = 4 by decide] at h6
    rw [show (4 + 10 : ZMod 12) = 2 by decide] at h4
    rw [show (2 + 10 : ZMod 12) = 0 by decide] at h2
    omega
  have hp0_eta_b : (η, η * sharpnessB) ∈ pathArcSet P₀ := by
    simpa using hb₀ 1 le_rfl (by decide)
  have hunused_eq :
      {e : SharpnessGroup × SharpnessGroup |
          (Digraph.cayley SharpnessGroup {sharpnessA, sharpnessB}).Adj e.1 e.2} \
        (pathArcSet P₀ ∪ pathArcSet P₁) =
      {((1 : SharpnessGroup), sharpnessA), (η, sharpnessB)} := by
    have hηa : η * sharpnessA = sharpnessB := by decide
    ext ⟨u, v⟩
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, cayley_pair_adj, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, hnot⟩
      push Not at hnot
      by_cases hu1 : u = 1
      · subst hu1
        rcases huv with rfl | rfl
        · left; simp
        · exact absurd (by simpa using hp1_one_b) hnot.2
      · by_cases huη : u = η
        · subst huη
          rcases huv with rfl | rfl
          · right; exact ⟨rfl, hηa⟩
          · exact absurd hp0_eta_b hnot.1
        · have hp0 := mem_pathArcSet_cayley_pair_or hP₀ (hlast₀_eq ▸ hu1)
          have hp1 := mem_pathArcSet_cayley_pair_or hP₁ (hlast₁_eq ▸ huη)
          rcases huv with rfl | rfl
          · rcases hp0 with ha | hb
            · exact absurd ha hnot.1
            · rcases hp1 with ha1 | hb1
              · exact absurd ha1 hnot.2
              · exact absurd hb1 (Set.disjoint_left.mp hdisj hb)
          · rcases hp0 with ha | hb
            · rcases hp1 with ha1 | hb1
              · exact absurd ha1 (Set.disjoint_left.mp hdisj ha)
              · exact absurd hb1 hnot.2
            · exact absurd hb hnot.1
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨.inl (one_mul _).symm, fun h ↦ ?_⟩
        rcases h with h0 | h1
        · exact not_mem_pathArcSet_getLast hP₀.ne_nil hP₀.nodup sharpnessA (hlast₀_eq ▸ h0)
        · exact not_both_mem_pathArcSet_cayley sharpness_hab hP₁.nodup 1 ⟨by simpa using h1,
            hp1_one_b⟩
      · refine ⟨.inl hηa.symm, fun h ↦ ?_⟩
        rcases h with h0 | h1
        · exact not_both_mem_pathArcSet_cayley sharpness_hab hP₀.nodup η ⟨hηa ▸ h0, hp0_eta_b⟩
        · exact not_mem_pathArcSet_getLast hP₁.ne_nil hP₁.nodup sharpnessB (hlast₁_eq ▸ h1)
  have hhead₀ : P₀.head hP₀.ne_nil = sharpnessB := by
    by_contra hne
    obtain ⟨u, hu⟩ := exists_mem_pathArcSet_of_ne_head hP₀.ne_nil
      (mem_of_isSpanningDirectedPath hP₀ sharpnessB) (Ne.symm hne)
    have hadj := (cayley_pair_adj sharpnessA sharpnessB u sharpnessB).mp
      (adj_of_mem_pathArcSet hP₀.isChain hu)
    rcases hadj with hua | hub
    · have hu_eq : u = η := by
        calc u = (u * sharpnessA) * sharpnessA⁻¹ := (mul_inv_cancel_right u sharpnessA).symm
          _ = sharpnessB * sharpnessA⁻¹ := by rw [← hua]
      subst hu_eq
      exact not_both_mem_pathArcSet_cayley sharpness_hab hP₀.nodup η
        ⟨(by decide : η * sharpnessA = sharpnessB) ▸ hu, hp0_eta_b⟩
    · have hu_eq : u = 1 := mul_right_cancel (hub.symm.trans (one_mul sharpnessB).symm)
      subst hu_eq
      exact not_mem_pathArcSet_getLast hP₀.ne_nil hP₀.nodup sharpnessB (hlast₀_eq ▸ hu)
  have hhead₁ : P₁.head hP₁.ne_nil = sharpnessA := by
    by_contra hne
    obtain ⟨u, hu⟩ := exists_mem_pathArcSet_of_ne_head hP₁.ne_nil
      (mem_of_isSpanningDirectedPath hP₁ sharpnessA) (Ne.symm hne)
    have hadj := (cayley_pair_adj sharpnessA sharpnessB u sharpnessA).mp
      (adj_of_mem_pathArcSet hP₁.isChain hu)
    rcases hadj with hua | hub
    · have hu_eq : u = 1 := mul_right_cancel (hua.symm.trans (one_mul sharpnessA).symm)
      subst hu_eq
      exact not_both_mem_pathArcSet_cayley sharpness_hab hP₁.nodup 1 ⟨by simpa using hu, hp1_one_b⟩
    · have hu_eq : u = η ^ 11 := by
        have hinv : sharpnessA * sharpnessB⁻¹ = η ^ 11 := by decide
        calc u = (u * sharpnessB) * sharpnessB⁻¹ := (mul_inv_cancel_right u sharpnessB).symm
          _ = sharpnessA * sharpnessB⁻¹ := by rw [← hub]
          _ = η ^ 11 := hinv
      subst hu_eq
      have hb11 : (η ^ 11, η ^ 11 * sharpnessB) ∈ pathArcSet P₀ := hb₀ 11 (by decide) (by decide)
      have htarget : η ^ 11 * sharpnessB = sharpnessA := by decide
      exact Set.disjoint_left.mp hdisj (htarget ▸ hb11) hu
  refine ⟨P₀, P₁, hP₀.ne_nil, hP₁.ne_nil, hExt, ?_, ?_, ?_⟩
  · rw [hhead₀, hlast₀_eq]; decide
  · rw [hhead₁, hlast₁_eq, hη]; decide
  · rw [hunused_eq, Set.image_insert_eq, Set.image_singleton]
    have hp1 : Prod.map sharpnessVertexNum sharpnessVertexNum ((1 : SharpnessGroup), sharpnessA) =
        (0, 12) := by decide
    have hp2 : Prod.map sharpnessVertexNum sharpnessVertexNum (η, sharpnessB) = (1, 13) := by
      rw [hη]; decide
    rw [hp1, hp2]

/-- Leaving nonterminal cosets `{1, 2}` free and prescribing `a` elsewhere yields a valid
prescribed coset extension in `SharpnessGroup`. -/
theorem hasPrescribedExtension_sharpness_pair :
    HasPrescribedExtension sharpnessA sharpnessB {1, 2} := by
  obtain ⟨P₀, P₁, _, _, hExt, _⟩ :=
    exists_prescribedCosetExtension_sharpness_endpoints_and_unused_arcs
  exact ⟨P₀, P₁, hExt⟩

end SharpnessExample

/-! ### Section 2: Nonabelian Example `(84, 21, 37, 28)` of Order `1764` -/

section NonabelianExample

/-- Concrete nonabelian metacyclic group of order `1764` realizing the parameters
`(q, g, r, t) = (84, 21, 37, 28)`. -/
abbrev NonabelianExampleGroup : Type :=
  CyclicExtension 84 21 (37 : ZMod 84) (28 : ZMod 84) (by decide) (by decide)

/-- First generator `a` of `NonabelianExampleGroup`. -/
def nonabelianA : NonabelianExampleGroup :=
  CyclicExtension.genA 84 21 (37 : ZMod 84) (28 : ZMod 84) (by decide) (by decide)

/-- Definitional unfolding of `nonabelianA`. -/
lemma nonabelianA_def :
    nonabelianA =
      CyclicExtension.genA 84 21 (37 : ZMod 84) (28 : ZMod 84) (by decide) (by decide) :=
  by rfl

/-- Second generator `b` of `NonabelianExampleGroup`. -/
def nonabelianB : NonabelianExampleGroup :=
  CyclicExtension.genB 84 21 (37 : ZMod 84) (28 : ZMod 84) (by decide) (by decide)

/-- Definitional unfolding of `nonabelianB`. -/
lemma nonabelianB_def :
    nonabelianB =
      CyclicExtension.genB 84 21 (37 : ZMod 84) (28 : ZMod 84) (by decide) (by decide) :=
  by rfl

/-- Prescribed nonterminal coset index subset
`{1, 2, 5, 6, 8, 9, 11, 12, 14, 15, 17, 20}` for the order-`1764` nonabelian example. -/
def exampleE₀ : Finset ℕ :=
  {1, 2, 5, 6, 8, 9, 11, 12, 14, 15, 17, 20}

/-- Definitional unfolding of `exampleE₀`. -/
lemma exampleE₀_def :
    exampleE₀ = ({1, 2, 5, 6, 8, 9, 11, 12, 14, 15, 17, 20} : Finset ℕ) := by rfl

/-- `NonabelianExampleGroup` has cardinality `1764`. -/
theorem card_nonabelianExampleGroup : Fintype.card NonabelianExampleGroup = 1764 := by
  rw [CyclicExtension.card_eq]

/-- The difference subgroup `diffSubgroup nonabelianA nonabelianB` is normal in
`NonabelianExampleGroup`. -/
instance instNormalDiffSubgroupNonabelian :
    (diffSubgroup nonabelianA nonabelianB).Normal := by
  rw [nonabelianA_def, nonabelianB_def]
  infer_instance

private lemma nonabelian_orderOf : orderOf (nonabelianB * nonabelianA⁻¹) = 84 :=
  CyclicExtension.orderOf_diff_genA_genB

private lemma nonabelian_index : (diffSubgroup nonabelianA nonabelianB).index = 21 :=
  CyclicExtension.index_diffSubgroup_genA_genB

private lemma nonabelian_coordR_val : (coordR nonabelianA nonabelianB).val = 37 :=
  CyclicExtension.coordR_val_genA_genB

private lemma nonabelian_coordT_val : (coordT nonabelianA nonabelianB).val = 28 :=
  CyclicExtension.coordT_val_genA_genB

private lemma nonabelian_hgen : Subgroup.closure {nonabelianA, nonabelianB} = ⊤ :=
  CyclicExtension.closure_genA_genB_eq_top

private lemma nonabelian_hg : 2 ≤ (diffSubgroup nonabelianA nonabelianB).index := by
  rw [nonabelian_index]; decide

/-- `nonabelianA` and `nonabelianB` do not commute in `NonabelianExampleGroup`. -/
theorem nonabelianA_mul_nonabelianB_ne :
    nonabelianA * nonabelianB ≠ nonabelianB * nonabelianA := by
  intro hcomm
  have : Fact (1 < orderOf (nonabelianB * nonabelianA⁻¹)) :=
    ⟨by rw [nonabelian_orderOf]; decide⟩
  have hconj : (nonabelianB * nonabelianA⁻¹) ^
      (1 : ZMod (orderOf (nonabelianB * nonabelianA⁻¹))).val =
      nonabelianA * (nonabelianB * nonabelianA⁻¹) * nonabelianA⁻¹ := by
    rw [ZMod.val_one, pow_one, ← mul_assoc nonabelianA nonabelianB, hcomm,
      mul_assoc nonabelianB nonabelianA nonabelianA⁻¹, mul_inv_cancel, mul_one]
  have hr1 : (1 : ZMod (orderOf (nonabelianB * nonabelianA⁻¹))) =
      coordR nonabelianA nonabelianB :=
    eq_coordR_of_pow_eq nonabelianA nonabelianB hconj
  have hval : (1 : ZMod (orderOf (nonabelianB * nonabelianA⁻¹))).val =
      (coordR nonabelianA nonabelianB).val :=
    congrArg ZMod.val hr1
  rw [ZMod.val_one, nonabelian_coordR_val] at hval
  omega

/-- `NonabelianExampleGroup` is noncommutative. -/
theorem exists_mul_ne_mul_nonabelianExampleGroup :
    ∃ x y : NonabelianExampleGroup, x * y ≠ y * x :=
  ⟨nonabelianA, nonabelianB, nonabelianA_mul_nonabelianB_ne⟩

private lemma nonabelianA_ne_nonabelianB : nonabelianA ≠ nonabelianB :=
  fun h ↦ nonabelianA_mul_nonabelianB_ne (by rw [h])

private lemma nonabelianA_ne_one : nonabelianA ≠ 1 :=
  fun h ↦ nonabelianA_mul_nonabelianB_ne (by rw [h, one_mul, mul_one])

private lemma nonabelianB_ne_one : nonabelianB ≠ 1 :=
  fun h ↦ nonabelianA_mul_nonabelianB_ne (by rw [h, mul_one, one_mul])

private lemma exampleE₀_subset_Ico : exampleE₀ ⊆ Finset.Ico 1 21 := by
  intro x hx
  rw [exampleE₀_def] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hx ⊢
  omega

/-- Generator distinctness, generation, difference-subgroup order and index, and canonical
parameters `(q, g, r, t) = (84, 21, 37, 28)` in `NonabelianExampleGroup`. -/
theorem nonabelian_generators_and_params :
    nonabelianA ≠ nonabelianB ∧
    nonabelianA ≠ 1 ∧
    nonabelianB ≠ 1 ∧
    Subgroup.closure {nonabelianA, nonabelianB} = ⊤ ∧
    orderOf (nonabelianB * nonabelianA⁻¹) = 84 ∧
    (diffSubgroup nonabelianA nonabelianB).index = 21 ∧
    (coordR nonabelianA nonabelianB).val = 37 ∧
    (coordT nonabelianA nonabelianB).val = 28 :=
  ⟨nonabelianA_ne_nonabelianB, nonabelianA_ne_one, nonabelianB_ne_one,
    nonabelian_hgen, nonabelian_orderOf, nonabelian_index,
    nonabelian_coordR_val, nonabelian_coordT_val⟩

/-- Return state `77`, return residues `76, 77, 78` for `exampleE₀`, `insert 3 exampleE₀`, and
`insert 18 (insert 3 exampleE₀)`, and their membership in `exceptionalSet 84 77`. -/
theorem nonabelian_stateB_and_returnResidues :
    (stateB (orderOf (nonabelianB * nonabelianA⁻¹)) (diffSubgroup nonabelianA nonabelianB).index
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)).val = 77 ∧
    (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB) exampleE₀).val = 76 ∧
    (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)
        (insert 3 exampleE₀)).val = 77 ∧
    (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)
        (insert 18 (insert 3 exampleE₀))).val = 78 ∧
    (76 : ZMod 84) ∈ exceptionalSet 84 77 ∧
    (77 : ZMod 84) ∈ exceptionalSet 84 77 ∧
    (78 : ZMod 84) ∉ exceptionalSet 84 77 := by
  have hcongr : ∀ E : Finset ℕ,
      (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB) E).val =
      (returnResidue 84 (37 : ZMod 84) (28 : ZMod 84) E).val :=
    returnResidue_val_congr nonabelian_orderOf (37 : ZMod 84) (28 : ZMod 84)
      nonabelian_coordR_val nonabelian_coordT_val
  have hB : (stateB (orderOf (nonabelianB * nonabelianA⁻¹))
      (diffSubgroup nonabelianA nonabelianB).index
      (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)).val = 77 := by
    rw [stateB_val_congr nonabelian_orderOf nonabelian_index (37 : ZMod 84) (28 : ZMod 84)
      nonabelian_coordR_val nonabelian_coordT_val]
    decide
  refine ⟨hB, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · rw [hcongr exampleE₀, exampleE₀_def]; decide
  · rw [hcongr (insert 3 exampleE₀), exampleE₀_def]; decide
  · rw [hcongr (insert 18 (insert 3 exampleE₀)), exampleE₀_def]; decide

/-- The prescribed subset `exampleE₀` has return residue `76 ∈ exceptionalSet 84 77` and admits
no prescribed coset extension in `NonabelianExampleGroup`. -/
theorem not_hasPrescribedExtension_nonabelian_base :
    ¬ HasPrescribedExtension nonabelianA nonabelianB exampleE₀ := by
  rw [hasPrescribedExtension_iff_setDist_le_one nonabelianA_ne_nonabelianB nonabelian_hgen
    nonabelian_hg]
  have hinter : exampleE₀ ∩ Finset.Ico 1 (diffSubgroup nonabelianA nonabelianB).index =
      exampleE₀ := by
    rw [nonabelian_index]
    exact Finset.inter_eq_left.mpr exampleE₀_subset_Ico
  rw [hinter]
  obtain ⟨hB, hu0, _, _, _, _, _⟩ := nonabelian_stateB_and_returnResidues
  have h1 : cutSpectrum (orderOf (nonabelianB * nonabelianA⁻¹))
      (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB) exampleE₀) =
      cutSpectrum 84 (76 : ZMod 84) :=
    cutSpectrum_eq_of_val_eq nonabelian_orderOf (76 : ZMod 84) (hu0.trans (by decide))
  have hsub := val_sub_eq_of_val_eq nonabelian_orderOf (76 : ZMod 84) (77 : ZMod 84)
    (hu0.trans (by decide)) (hB.trans (by decide))
  have h2 : cutSpectrum (orderOf (nonabelianB * nonabelianA⁻¹))
      (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
          (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB) exampleE₀ -
        stateB (orderOf (nonabelianB * nonabelianA⁻¹)) (diffSubgroup nonabelianA nonabelianB).index
          (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)) =
      cutSpectrum 84 (-1 : ZMod 84) :=
    cutSpectrum_eq_of_val_eq nonabelian_orderOf (-1 : ZMod 84) (hsub.trans (by decide))
  rw [h1, h2, setDist_comm, setDist_cutSpectrum_neg_one]
  decide

/-- The prescribed subset `insert 3 exampleE₀` has return residue `77 ∈ exceptionalSet 84 77` and
admits no prescribed coset extension in `NonabelianExampleGroup`. -/
theorem not_hasPrescribedExtension_nonabelian_insert_three :
    ¬ HasPrescribedExtension nonabelianA nonabelianB (insert 3 exampleE₀) := by
  rw [hasPrescribedExtension_iff_setDist_le_one nonabelianA_ne_nonabelianB nonabelian_hgen
    nonabelian_hg]
  have hinter :
      insert 3 exampleE₀ ∩ Finset.Ico 1 (diffSubgroup nonabelianA nonabelianB).index =
        insert 3 exampleE₀ := by
    rw [nonabelian_index, Finset.inter_eq_left, Finset.insert_subset_iff]
    exact ⟨by decide, exampleE₀_subset_Ico⟩
  rw [hinter]
  obtain ⟨hB, _, hu3, _, _, _, _⟩ := nonabelian_stateB_and_returnResidues
  have h1 : cutSpectrum (orderOf (nonabelianB * nonabelianA⁻¹))
      (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB) (insert 3 exampleE₀)) =
      cutSpectrum 84 (77 : ZMod 84) :=
    cutSpectrum_eq_of_val_eq nonabelian_orderOf (77 : ZMod 84) (hu3.trans (by decide))
  have hsub := val_sub_eq_of_val_eq nonabelian_orderOf (77 : ZMod 84) (77 : ZMod 84)
    (hu3.trans (by decide)) (hB.trans (by decide))
  have h2 : cutSpectrum (orderOf (nonabelianB * nonabelianA⁻¹))
      (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
          (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB) (insert 3 exampleE₀) -
        stateB (orderOf (nonabelianB * nonabelianA⁻¹)) (diffSubgroup nonabelianA nonabelianB).index
          (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)) =
      cutSpectrum 84 (0 : ZMod 84) :=
    cutSpectrum_eq_of_val_eq nonabelian_orderOf (0 : ZMod 84) (hsub.trans (by decide))
  rw [h1, h2, setDist_comm, setDist_cutSpectrum_zero]
  decide

/-- Cut `1` lies in `cutSpectrum 84 78`, and cut `2` lies in `cutSpectrum 84 (78 - 77)`. -/
theorem cuts_mem_cutSpectrum_nonabelian :
    1 ∈ cutSpectrum 84 (78 : ZMod 84) ∧ 2 ∈ cutSpectrum 84 ((78 : ZMod 84) - 77) := by
  constructor
  · have hmem := min'_mem (cutSpectrum 84 (78 : ZMod 84)) (nonempty_cutSpectrum 84 (78 : ZMod 84))
    rwa [min_cutSpectrum, show Nat.gcd 84 ((78 : ZMod 84) + 1).val = 1 by decide] at hmem
  · have hmem := min'_mem (cutSpectrum 84 ((78 : ZMod 84) - 77))
      (nonempty_cutSpectrum 84 ((78 : ZMod 84) - 77))
    rwa [min_cutSpectrum, show Nat.gcd 84 (((78 : ZMod 84) - 77) + 1).val = 2 by decide] at hmem

/-- Selecting both free cosets `3` and `18` (`insert 18 (insert 3 exampleE₀)`) yields a prescribed
coset extension in `NonabelianExampleGroup` realized by two arc-disjoint Hamiltonian paths of
`1764` vertices each. -/
theorem hasPrescribedExtension_nonabelian_insert_pair :
    HasPrescribedExtension nonabelianA nonabelianB (insert 18 (insert 3 exampleE₀)) ∧
    ∃ P₀ P₁ : List NonabelianExampleGroup,
      PrescribedCosetExtension nonabelianA nonabelianB (insert 18 (insert 3 exampleE₀)) P₀ P₁ ∧
      P₀.length = 1764 ∧ P₁.length = 1764 := by
  let E₂ : Finset ℕ := insert 18 (insert 3 exampleE₀)
  have hinter : E₂ ∩ Finset.Ico 1 (diffSubgroup nonabelianA nonabelianB).index = E₂ := by
    dsimp only [E₂]
    rw [nonabelian_index, Finset.inter_eq_left, Finset.insert_subset_iff,
      Finset.insert_subset_iff]
    exact ⟨by decide, by decide, exampleE₀_subset_Ico⟩
  obtain ⟨hB, _, _, hu18, _, _, _⟩ := nonabelian_stateB_and_returnResidues
  obtain ⟨hs84, hv84⟩ := cuts_mem_cutSpectrum_nonabelian
  have hs : 1 ∈ cutSpectrum (orderOf (nonabelianB * nonabelianA⁻¹))
      (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
        (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)
        (E₂ ∩ Finset.Ico 1 (diffSubgroup nonabelianA nonabelianB).index)) := by
    rw [hinter,
      cutSpectrum_eq_of_val_eq nonabelian_orderOf (78 : ZMod 84) (hu18.trans (by decide))]
    exact hs84
  have hv : 2 ∈ cutSpectrum (orderOf (nonabelianB * nonabelianA⁻¹))
      (returnResidue (orderOf (nonabelianB * nonabelianA⁻¹))
          (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)
          (E₂ ∩ Finset.Ico 1 (diffSubgroup nonabelianA nonabelianB).index) -
        stateB (orderOf (nonabelianB * nonabelianA⁻¹)) (diffSubgroup nonabelianA nonabelianB).index
          (coordR nonabelianA nonabelianB) (coordT nonabelianA nonabelianB)) := by
    have hsub := val_sub_eq_of_val_eq nonabelian_orderOf (78 : ZMod 84) (77 : ZMod 84)
      (hu18.trans (by decide)) (hB.trans (by decide))
    rw [hinter, cutSpectrum_eq_of_val_eq nonabelian_orderOf ((78 : ZMod 84) - 77) hsub]
    exact hv84
  obtain ⟨P₀, P₁, hExt, _, _⟩ :=
    exists_prescribedCosetExtension_of_cutSpectrum nonabelianA_ne_nonabelianB nonabelian_hgen
      nonabelian_hg E₂ hs hv (by decide)
  exact ⟨⟨P₀, P₁, hExt⟩, P₀, P₁, hExt,
    hExt.1.1.length_eq.trans card_nonabelianExampleGroup,
    hExt.1.2.1.length_eq.trans card_nonabelianExampleGroup⟩

end NonabelianExample

/-! ### Section 3: Beyond Normal Difference Subgroups — `DihedralGroup 4` -/

section DihedralObstruction

/-- Rotation generator `a = r 1` of order `4` in `DihedralGroup 4`. -/
def d8A : DihedralGroup 4 := DihedralGroup.r 1

/-- Definitional unfolding of `d8A`. -/
lemma d8A_def : d8A = DihedralGroup.r 1 := by rfl

/-- Reflection generator `b = sr 0` of order `2` in `DihedralGroup 4`. -/
def d8B : DihedralGroup 4 := DihedralGroup.sr 0

/-- Definitional unfolding of `d8B`. -/
lemma d8B_def : d8B = DihedralGroup.sr 0 := by rfl

/-- Explicit `8`-vertex Hamiltonian path corresponding to the word `a^3 b a^3` in
`Digraph.cayley (DihedralGroup 4) {d8A, d8B}`. -/
def d8HamiltonPath : List (DihedralGroup 4) :=
  [1, d8A, d8A ^ 2, d8A ^ 3, d8A ^ 3 * d8B, d8A ^ 3 * d8B * d8A,
    d8A ^ 3 * d8B * d8A ^ 2, d8A ^ 3 * d8B * d8A ^ 3]

/-- Definitional unfolding of `d8HamiltonPath`. -/
lemma d8HamiltonPath_def :
    d8HamiltonPath =
      [1, d8A, d8A ^ 2, d8A ^ 3, d8A ^ 3 * d8B, d8A ^ 3 * d8B * d8A,
        d8A ^ 3 * d8B * d8A ^ 2, d8A ^ 3 * d8B * d8A ^ 3] := by rfl

/-- Contrast generator `a * b = sr 3` on `DihedralGroup 4`. -/
def d8ContrastB : DihedralGroup 4 := d8A * d8B

/-- Definitional unfolding of `d8ContrastB`. -/
lemma d8ContrastB_def : d8ContrastB = d8A * d8B := by rfl

private lemma mem_diffSubgroup_d8_iff (x : DihedralGroup 4) :
    x ∈ diffSubgroup d8A d8B ↔ x = .r 0 ∨ x = .sr 3 := by
  rw [mem_diffSubgroup_iff]
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hsq : (d8B * d8A⁻¹) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, zpow_mul, hsq, one_zpow]
      left; rfl
    · rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
      right; decide
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · have hsr : DihedralGroup.sr (3 : ZMod 4) = d8B * d8A⁻¹ := by decide
      rw [hsr]
      exact Subgroup.mem_zpowers _

private lemma closure_d8A_d8B_eq_top :
    Subgroup.closure ({d8A, d8B} : Set (DihedralGroup 4)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  have ha : d8A ∈ Subgroup.closure ({d8A, d8B} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (by simp)
  have hb : d8B ∈ Subgroup.closure ({d8A, d8B} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (by simp)
  have hr : ∀ j : ZMod 4, DihedralGroup.r j = d8A ^ j.val := by decide
  have hsr : ∀ j : ZMod 4, DihedralGroup.sr j = d8B * d8A ^ j.val := by decide
  rintro (j | j)
  · rw [hr j]
    exact Subgroup.pow_mem _ ha j.val
  · rw [hsr j]
    exact Subgroup.mul_mem _ hb (Subgroup.pow_mem _ ha j.val)

/-- Order, nilpotency, presentation relations, generation, and difference subgroup `⟨a * b⟩`
for `(d8A, d8B)` in `DihedralGroup 4`. -/
theorem d8_generators_and_relations :
    Fintype.card (DihedralGroup 4) = 8 ∧
    Group.IsNilpotent (DihedralGroup 4) ∧
    d8A ≠ d8B ∧
    d8A ≠ 1 ∧
    d8B ≠ 1 ∧
    d8A ^ 4 = 1 ∧
    d8B ^ 2 = 1 ∧
    d8B * d8A * d8B⁻¹ = d8A⁻¹ ∧
    Subgroup.closure {d8A, d8B} = ⊤ ∧
    diffSubgroup d8A d8B = Subgroup.zpowers (d8A * d8B) := by
  refine ⟨by decide, DihedralGroup.isNilpotent_four, by decide, by decide, by decide,
    by decide, by decide, by decide, closure_d8A_d8B_eq_top, ?_⟩
  rw [diffSubgroup_def, show d8B * d8A⁻¹ = d8A * d8B by decide]

/-- The difference subgroup `diffSubgroup d8A d8B = ⟨d8A * d8B⟩` is not normal in
`DihedralGroup 4`. -/
theorem not_normal_diffSubgroup_d8 : ¬ (diffSubgroup d8A d8B).Normal := by
  intro hN
  have hmem : d8A * (d8B * d8A⁻¹) * d8A⁻¹ ∈ diffSubgroup d8A d8B :=
    hN.conj_mem (d8B * d8A⁻¹) (Subgroup.mem_zpowers _) d8A
  rw [mem_diffSubgroup_d8_iff] at hmem
  revert hmem
  decide

/-- `d8HamiltonPath` (`a^3 b a^3`) is a spanning directed Hamiltonian path in
`Digraph.cayley (DihedralGroup 4) {d8A, d8B}`. -/
theorem isSpanningDirectedPath_d8HamiltonPath :
    IsSpanningDirectedPath (Digraph.cayley (DihedralGroup 4) {d8A, d8B}) d8HamiltonPath := by
  refine ⟨⟨by simp [d8HamiltonPath_def], by rw [d8HamiltonPath_def]; decide, ?_⟩,
    by rw [d8HamiltonPath_def]; decide⟩
  rw [d8HamiltonPath_def]
  simp only [List.isChain_cons_cons, List.isChain_singleton, cayley_pair_adj, and_true]
  decide

private lemma d8_no_b_coset12 {P : List (DihedralGroup 4)} (hnd : P.Nodup)
    (hb1 : ∀ u ∈ diffSubgroup d8A d8B,
      (DihedralGroup.r 1 * u, (DihedralGroup.r 1 * u) * d8B) ∈ pathArcSet P)
    (hb2 : ∀ u ∈ diffSubgroup d8A d8B,
      (DihedralGroup.r 2 * u, (DihedralGroup.r 2 * u) * d8B) ∈ pathArcSet P) :
    False := by
  have hsr3 : DihedralGroup.sr (3 : ZMod 4) ∈ diffSubgroup d8A d8B :=
    (mem_diffSubgroup_d8_iff _).mpr (.inr rfl)
  have hr0 : DihedralGroup.r (0 : ZMod 4) ∈ diffSubgroup d8A d8B :=
    (mem_diffSubgroup_d8_iff _).mpr (.inl rfl)
  have e1 := hb1 (.sr 3) hsr3
  have e2 := hb2 (.r 0) hr0
  rw [show (DihedralGroup.r (1 : ZMod 4) * .sr 3, (DihedralGroup.r 1 * .sr 3) * d8B) =
    (.sr 2, .r 2) by decide] at e1
  rw [show (DihedralGroup.r (2 : ZMod 4) * .r 0, (DihedralGroup.r 2 * .r 0) * d8B) =
    (.r 2, .sr 2) by decide] at e2
  have i1 := idxOf_lt_of_mem_pathArcSet hnd e1
  have i2 := idxOf_lt_of_mem_pathArcSet hnd e2
  omega

private lemma d8_no_b_coset23 {P : List (DihedralGroup 4)} (hnd : P.Nodup)
    (hb2 : ∀ u ∈ diffSubgroup d8A d8B,
      (DihedralGroup.r 2 * u, (DihedralGroup.r 2 * u) * d8B) ∈ pathArcSet P)
    (hb3 : ∀ u ∈ diffSubgroup d8A d8B,
      (DihedralGroup.r 3 * u, (DihedralGroup.r 3 * u) * d8B) ∈ pathArcSet P) :
    False := by
  have hsr3 : DihedralGroup.sr (3 : ZMod 4) ∈ diffSubgroup d8A d8B :=
    (mem_diffSubgroup_d8_iff _).mpr (.inr rfl)
  have hr0 : DihedralGroup.r (0 : ZMod 4) ∈ diffSubgroup d8A d8B :=
    (mem_diffSubgroup_d8_iff _).mpr (.inl rfl)
  have e1 := hb2 (.sr 3) hsr3
  have e2 := hb3 (.r 0) hr0
  rw [show (DihedralGroup.r (2 : ZMod 4) * .sr 3, (DihedralGroup.r 2 * .sr 3) * d8B) =
    (.sr 1, .r 3) by decide] at e1
  rw [show (DihedralGroup.r (3 : ZMod 4) * .r 0, (DihedralGroup.r 3 * .r 0) * d8B) =
    (.r 3, .sr 1) by decide] at e2
  have i1 := idxOf_lt_of_mem_pathArcSet hnd e1
  have i2 := idxOf_lt_of_mem_pathArcSet hnd e2
  omega

private lemma d8_no_bab_cosets {P : List (DihedralGroup 4)} (hnd : P.Nodup)
    (hb1 : ∀ u ∈ diffSubgroup d8A d8B,
      (DihedralGroup.r 1 * u, (DihedralGroup.r 1 * u) * d8B) ∈ pathArcSet P)
    (ha2 : ∀ u ∈ diffSubgroup d8A d8B,
      (DihedralGroup.r 2 * u, (DihedralGroup.r 2 * u) * d8A) ∈ pathArcSet P)
    (hb3 : ∀ u ∈ diffSubgroup d8A d8B,
      (DihedralGroup.r 3 * u, (DihedralGroup.r 3 * u) * d8B) ∈ pathArcSet P) :
    False := by
  have hsr3 : DihedralGroup.sr (3 : ZMod 4) ∈ diffSubgroup d8A d8B :=
    (mem_diffSubgroup_d8_iff _).mpr (.inr rfl)
  have hr0 : DihedralGroup.r (0 : ZMod 4) ∈ diffSubgroup d8A d8B :=
    (mem_diffSubgroup_d8_iff _).mpr (.inl rfl)
  have e1 := ha2 (.r 0) hr0
  have e2 := hb3 (.r 0) hr0
  have e3 := ha2 (.sr 3) hsr3
  have e4 := hb1 (.sr 3) hsr3
  rw [show (DihedralGroup.r (2 : ZMod 4) * .r 0, (DihedralGroup.r 2 * .r 0) * d8A) =
    (.r 2, .r 3) by decide] at e1
  rw [show (DihedralGroup.r (3 : ZMod 4) * .r 0, (DihedralGroup.r 3 * .r 0) * d8B) =
    (.r 3, .sr 1) by decide] at e2
  rw [show (DihedralGroup.r (2 : ZMod 4) * .sr 3, (DihedralGroup.r 2 * .sr 3) * d8A) =
    (.sr 1, .sr 2) by decide] at e3
  rw [show (DihedralGroup.r (1 : ZMod 4) * .sr 3, (DihedralGroup.r 1 * .sr 3) * d8B) =
    (.sr 2, .r 2) by decide] at e4
  have i1 := idxOf_lt_of_mem_pathArcSet hnd e1
  have i2 := idxOf_lt_of_mem_pathArcSet hnd e2
  have i3 := idxOf_lt_of_mem_pathArcSet hnd e3
  have i4 := idxOf_lt_of_mem_pathArcSet hnd e4
  omega

/-- The Cayley digraph `Digraph.cayley (DihedralGroup 4) {d8A, d8B}` has no two arc-disjoint
Hamiltonian paths. -/
theorem not_hasTwoArcDisjointHamiltonPaths_d8 :
    ¬ HasTwoArcDisjointHamiltonPaths (Digraph.cayley (DihedralGroup 4) {d8A, d8B}) := by
  intro htwo
  have hab : d8A ≠ d8B := by decide
  obtain ⟨P₀, P₁, hP, ⟨y₀, hy₀, hlast₀⟩, ⟨y₁, hy₁, hlast₁⟩⟩ :=
    exists_terminal_in_diffSubgroup_of_hasTwoArcDisjointHamiltonPaths hab htwo
  have hτ₀ : P₀.getLast hP.1.ne_nil ∈ diffSubgroup d8A d8B := by
    rw [List.getLast?_eq_some_getLast hP.1.ne_nil] at hlast₀
    rwa [Option.some.inj hlast₀]
  have hτ₁ : P₁.getLast hP.2.1.ne_nil ∈ diffSubgroup d8A d8B := by
    rw [List.getLast?_eq_some_getLast hP.2.1.ne_nil] at hlast₁
    rwa [Option.some.inj hlast₁]
  have hnot_mem : ∀ g : DihedralGroup 4,
      (g = .r 1 ∨ g = .r 2 ∨ g = .r 3) →
      ∀ τ ∈ diffSubgroup d8A d8B, g⁻¹ * τ ∉ diffSubgroup d8A d8B := by
    intro g hg τ hτ
    rw [mem_diffSubgroup_d8_iff] at hτ ⊢
    rcases hg with rfl | rfl | rfl <;> rcases hτ with rfl | rfl <;> decide
  have hopp : ∀ g : DihedralGroup 4, (g = .r 1 ∨ g = .r 2 ∨ g = .r 3) →
      ((∀ u ∈ diffSubgroup d8A d8B, (g * u, (g * u) * d8A) ∈ pathArcSet P₀) ∧
        (∀ u ∈ diffSubgroup d8A d8B, (g * u, (g * u) * d8B) ∈ pathArcSet P₁)) ∨
      ((∀ u ∈ diffSubgroup d8A d8B, (g * u, (g * u) * d8B) ∈ pathArcSet P₀) ∧
        (∀ u ∈ diffSubgroup d8A d8B, (g * u, (g * u) * d8A) ∈ pathArcSet P₁)) := by
    intro g hg
    have hc0 := arc_forcing_nonterminal_coset hab hP.1 (hnot_mem g hg _ hτ₀)
    have hc1 := arc_forcing_nonterminal_coset hab hP.2.1 (hnot_mem g hg _ hτ₁)
    have hone : (1 : DihedralGroup 4) ∈ diffSubgroup d8A d8B := (diffSubgroup d8A d8B).one_mem
    rcases hc0 with ha0 | hb0
    · left
      refine ⟨ha0, hc1.resolve_left fun ha1 ↦ ?_⟩
      exact Set.disjoint_left.mp hP.2.2 (ha0 1 hone) (ha1 1 hone)
    · right
      refine ⟨hb0, hc1.resolve_right fun hb1 ↦ ?_⟩
      exact Set.disjoint_left.mp hP.2.2 (hb0 1 hone) (hb1 1 hone)
  rcases hopp (.r 1) (.inl rfl) with ⟨ha0_1, hb1_1⟩ | ⟨hb0_1, ha1_1⟩ <;>
    rcases hopp (.r 2) (.inr (.inl rfl)) with ⟨ha0_2, hb1_2⟩ | ⟨hb0_2, ha1_2⟩ <;>
    rcases hopp (.r 3) (.inr (.inr rfl)) with ⟨ha0_3, hb1_3⟩ | ⟨hb0_3, ha1_3⟩
  · exact d8_no_b_coset12 hP.2.1.nodup hb1_1 hb1_2
  · exact d8_no_b_coset12 hP.2.1.nodup hb1_1 hb1_2
  · exact d8_no_bab_cosets hP.2.1.nodup hb1_1 ha1_2 hb1_3
  · exact d8_no_b_coset23 hP.1.nodup hb0_2 hb0_3
  · exact d8_no_b_coset23 hP.2.1.nodup hb1_2 hb1_3
  · exact d8_no_bab_cosets hP.1.nodup hb0_1 ha0_2 hb0_3
  · exact d8_no_b_coset12 hP.1.nodup hb0_1 hb0_2
  · exact d8_no_b_coset12 hP.1.nodup hb0_1 hb0_2

/-- There exists a finite nilpotent group (`DihedralGroup 4`) with distinct nonidentity generators
`a, b` whose Cayley digraph has a Hamiltonian path yet no two arc-disjoint Hamiltonian paths. -/
theorem exists_nilpotent_group_hamiltonPath_not_two_arcDisjoint :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Group.IsNilpotent G) (a b : G),
      a ≠ b ∧ a ≠ 1 ∧ b ≠ 1 ∧ Subgroup.closure {a, b} = ⊤ ∧
      (∃ P, IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) ∧
      ¬ HasTwoArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) :=
  ⟨DihedralGroup 4, inferInstance, inferInstance, DihedralGroup.isNilpotent_four, d8A, d8B,
    by decide, by decide, by decide, closure_d8A_d8B_eq_top,
    ⟨d8HamiltonPath, isSpanningDirectedPath_d8HamiltonPath⟩,
    not_hasTwoArcDisjointHamiltonPaths_d8⟩

/-- Basic generator properties and normal difference subgroup `⟨d8A⟩` for the contrast pair
`(d8B, d8ContrastB)` on `DihedralGroup 4`. -/
theorem d8_contrast_generators :
    d8B ≠ d8ContrastB ∧
    d8B ≠ 1 ∧
    d8ContrastB ≠ 1 ∧
    Subgroup.closure {d8B, d8ContrastB} = ⊤ ∧
    diffSubgroup d8B d8ContrastB = Subgroup.zpowers d8A := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · refine top_unique ?_
    rw [← closure_d8A_d8B_eq_top, Subgroup.closure_le]
    have hb : d8B ∈ Subgroup.closure ({d8B, d8ContrastB} : Set (DihedralGroup 4)) :=
      Subgroup.subset_closure (by simp)
    have hc : d8ContrastB ∈ Subgroup.closure ({d8B, d8ContrastB} : Set (DihedralGroup 4)) :=
      Subgroup.subset_closure (by simp)
    have ha : d8A ∈ Subgroup.closure ({d8B, d8ContrastB} : Set (DihedralGroup 4)) := by
      rw [show d8A = d8ContrastB * d8B by decide]
      exact Subgroup.mul_mem _ hc hb
    intro y hy
    rcases hy with rfl | hy'
    · exact ha
    · rw [Set.mem_singleton_iff] at hy'
      exact hy' ▸ hb
  · rw [diffSubgroup_def, show d8ContrastB * d8B⁻¹ = d8A by decide]

/-- For the contrast pair `(d8B, d8ContrastB)`, the difference subgroup `⟨d8A⟩` is normal in
`DihedralGroup 4`. -/
theorem normal_diffSubgroup_d8_contrast : (diffSubgroup d8B d8ContrastB).Normal := by
  rw [d8_contrast_generators.2.2.2.2]
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  rcases g with i | i
  · have hcomm : DihedralGroup.r i * d8A * (DihedralGroup.r i)⁻¹ = d8A := by
      fin_cases i <;> decide
    have hpow : DihedralGroup.r i * d8A ^ k * (DihedralGroup.r i)⁻¹ = d8A ^ k := by
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, hcomm]
    rw [hpow]
    exact Subgroup.zpow_mem_zpowers d8A k
  · have hinv : DihedralGroup.sr i * d8A * (DihedralGroup.sr i)⁻¹ = d8A⁻¹ := by
      fin_cases i <;> decide
    have hpow : DihedralGroup.sr i * d8A ^ k * (DihedralGroup.sr i)⁻¹ = d8A ^ (-k) := by
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, hinv, inv_zpow, zpow_neg]
    rw [hpow]
    exact Subgroup.zpow_mem_zpowers d8A (-k)

private def d8ContrastPath₀ : List (DihedralGroup 4) :=
  [.r 0, .sr 0, .r 3, .sr 1, .r 2, .sr 2, .r 1, .sr 3]

private def d8ContrastPath₁ : List (DihedralGroup 4) :=
  [.r 0, .sr 3, .r 1, .sr 2, .r 2, .sr 1, .r 3, .sr 0]

/-- In contrast to `{d8A, d8B}`, the Cayley digraph `Digraph.cayley (DihedralGroup 4)
{d8B, d8ContrastB}` has two arc-disjoint Hamiltonian paths. -/
theorem hasTwoArcDisjointHamiltonPaths_d8_contrast :
    HasTwoArcDisjointHamiltonPaths (Digraph.cayley (DihedralGroup 4) {d8B, d8ContrastB}) := by
  refine ⟨d8ContrastPath₀, d8ContrastPath₁, ?_, ?_, ?_⟩
  · refine ⟨⟨by decide, by decide, ?_⟩, by decide⟩
    dsimp only [d8ContrastPath₀]
    simp only [List.isChain_cons_cons, List.isChain_singleton, cayley_pair_adj, and_true]
    decide
  · refine ⟨⟨by decide, by decide, ?_⟩, by decide⟩
    dsimp only [d8ContrastPath₁]
    simp only [List.isChain_cons_cons, List.isChain_singleton, cayley_pair_adj, and_true]
    decide
  · rw [Set.disjoint_left]
    rintro ⟨u, v⟩ h0 h1
    rw [mem_pathArcSet_iff] at h0 h1
    revert u v h0 h1
    decide

end DihedralObstruction

end Papers.arxiv_2610_03763
