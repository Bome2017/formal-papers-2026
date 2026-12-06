module

/-
Source paper attribution (adapted work):
Adapted from S. Bardyla, L. Elliott, and Y. Péresse, "Maximal subgroups of homeomorphism groups",
arXiv:2608.28211 (v1), https://arxiv.org/abs/2608.28211. Copyright © 2026 S. Bardyla, L. Elliott,
and Y. Péresse, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (subject to the Section 5 disclaimer of
warranties: provided without warranties of any kind). This file is an AI-generated Lean 4
adaptation of the source preprint and does not imply endorsement by the authors or licensor.
-/

public import PaperLib.SetTheory.Ordinal.Compactification
public import PaperLib.Topology.Instances.CantorSpace
public import PaperLib.Topology.Order.SorgenfreyLine
public import Papers.arxiv_2608_28211.Homeoclastic
import PaperLib.Topology.Instances.BrouwerCantor
import PaperLib.Topology.Instances.SequenceMetric
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.CountableDenseLinearOrder
/-!
# Clopen Self-Similarity and Concrete Homeoclastic Spaces

This module establishes general zero-dimensional self-similarity criteria for homeoclastic and
$\aleph_0$-homeoclastic spaces and verifies all concrete topological examples from Section 2 of
S. Bardyla, L. Elliott, and Y. Péresse, *Maximal subgroups of homeomorphism groups*
(`arXiv:2608.28211v1`), proved under standard Lean axioms.

## Main declarations

- **General zero-dimensional self-similarity criteria**:
  `TopologicalSpace.isTopologicalMoiety_iff_isClopen_nonempty_ne_univ`,
  `TopologicalSpace.isHomeoclastic_of_clopen_homeomorph`,
  `TopologicalSpace.isKappaHomeoclastic_aleph0_of_nat_prod_homeomorph`,
  `TopologicalSpace.not_isKappaHomeoclastic_of_compactSpace`,
  `Homeomorph.isKappaHomeoclastic_aleph0_iff`.
- **Rational numbers $\mathbb{Q}$**: `Rat.orderTopology_subtype_of_isOpen`,
  `Rat.nonempty_orderIso_of_isOpen`, `Rat.nonempty_homeomorph_of_isOpen`,
  `Rat.nonempty_homeomorph_of_isClopen`, `Rat.nonempty_nat_prod_homeomorph`,
  `Rat.isTopologicalMoiety_iff`, `Rat.isHomeoclastic`, `Rat.isKappaHomeoclastic_aleph0`.
- **Baire space $\mathbb{N}^{\mathbb{N}}$**: `PiNat.wordCylinderHomeomorph`,
  `PiNat.exists_nat_wordCylinder_partition_of_isOpen`, `PiNat.nonempty_baire_homeomorph_of_isOpen`,
  `PiNat.nonempty_baire_homeomorph_of_isClopen`, `PiNat.isTopologicalMoiety_baire_iff`,
  `PiNat.isHomeoclastic_baire`, `PiNat.isKappaHomeoclastic_aleph0_baire`.
- **Cantor space $2^{\mathbb{N}}$, $\mathbb{N} \times 2^{\mathbb{N}}$, and punctured Cantor**:
  `PiNat.exists_finset_wordCylinder_eq_of_isClopen`, `PiNat.nonempty_cantor_homeomorph_of_isClopen`,
  `PiNat.isTopologicalMoiety_cantor_iff`, `PiNat.isHomeoclastic_cantor`,
  `PiNat.not_isKappaHomeoclastic_cantor`, `PiNat.isKappaHomeoclastic_aleph0_nat_prod_cantor`,
  `PiNat.isHomeoclastic_nat_prod_cantor`, `PiNat.puncturedCantorHomeomorph`.
- **Ordinal $\omega^2$ and $\mathbb{N} \times \alpha(\mathbb{N})$**:
  `Ordinal.iioOmega0SqHomeomorphNatProdOnePoint`,
  `Ordinal.nonempty_iio_omega0_sq_homeomorph_nat_prod_harmonic`,
  `TopologicalSpace.nonempty_homeomorph_nat_prod_onePoint_iff`,
  `TopologicalSpace.isKappaHomeoclastic_aleph0_nat_prod_onePoint`,
  `TopologicalSpace.isHomeoclastic_nat_prod_onePoint`, `Ordinal.isHomeoclastic_iio_omega0_sq`,
  `Ordinal.isKappaHomeoclastic_aleph0_iio_omega0_sq`.
- **Sorgenfrey line $\mathbb{S}$**:
  `TopologicalSpace.SorgenfreyLine.nonempty_homeomorph_nat_prod_Ico_zero_one`,
  `TopologicalSpace.SorgenfreyLine.nonempty_Ico_homeomorph`,
  `TopologicalSpace.SorgenfreyLine.nonempty_nat_prod_homeomorph`,
  `TopologicalSpace.SorgenfreyLine.nonempty_homeomorph_of_isClopen`,
  `TopologicalSpace.SorgenfreyLine.isTopologicalMoiety_iff`,
  `TopologicalSpace.SorgenfreyLine.isHomeoclastic`,
  `TopologicalSpace.SorgenfreyLine.isKappaHomeoclastic_aleph0`.

## Source correspondence

- Section 2 (`Moieties.tex`, lines 219–230):
  - Example 2.4(ii) (line 222): `Rat.nonempty_homeomorph_of_isClopen`,
    `Rat.nonempty_nat_prod_homeomorph`, `Rat.isHomeoclastic`, `Rat.isKappaHomeoclastic_aleph0`.
  - Example 2.4(iii) (line 223): `PiNat.exists_nat_wordCylinder_partition_of_isOpen`,
    `PiNat.nonempty_baire_homeomorph_of_isClopen`, `PiNat.isHomeoclastic_baire`,
    `PiNat.isKappaHomeoclastic_aleph0_baire`.
  - Example 2.4(iv)–(v) (lines 224–225): `PiNat.exists_finset_wordCylinder_eq_of_isClopen`,
    `PiNat.nonempty_cantor_homeomorph_of_isClopen`, `PiNat.isHomeoclastic_cantor`,
    `TopologicalSpace.not_isKappaHomeoclastic_of_compactSpace`,
    `PiNat.not_isKappaHomeoclastic_cantor`, `PiNat.isKappaHomeoclastic_aleph0_nat_prod_cantor`.
  - Example 2.4(vi) (line 226): `Ordinal.iioOmega0SqHomeomorphNatProdOnePoint`,
    `Ordinal.nonempty_iio_omega0_sq_homeomorph_nat_prod_harmonic`,
    `TopologicalSpace.nonempty_homeomorph_nat_prod_onePoint_iff`,
    `Ordinal.isKappaHomeoclastic_aleph0_iio_omega0_sq`.
  - Example 2.4(vii) (lines 227–230):
    `TopologicalSpace.SorgenfreyLine.nonempty_homeomorph_nat_prod_Ico_zero_one`,
    `TopologicalSpace.SorgenfreyLine.nonempty_Ico_homeomorph`,
    `TopologicalSpace.SorgenfreyLine.nonempty_homeomorph_of_isClopen`,
    `TopologicalSpace.SorgenfreyLine.isHomeoclastic`,
    `TopologicalSpace.SorgenfreyLine.isKappaHomeoclastic_aleph0`.
  - Punctured Cantor space (line 305): `PiNat.puncturedCantorHomeomorph`.

## Formalization Notes

None.
-/

public section

open scoped Cardinal Filter Ordinal Topology
open Function Set OnePoint

universe u v

namespace Papers.arxiv_2608_28211

open Papers.arxiv_2608_28211.TopologicalSpace
open _root_.TopologicalSpace (IsTopologicalBasis isTopologicalBasis_of_isOpen_of_nhds
  generateFrom GenerateOpen)

/-! ### Private topological disjoint-union helpers -/
section PrivateHelpers

private noncomputable def homeomorphDisjointOpenUnion {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hdj : Disjoint A B) : A ⊕ B ≃ₜ ↥(A ∪ B) := by
  let f : A ⊕ B → ↥(A ∪ B) :=
    Sum.elim (Set.inclusion subset_union_left) (Set.inclusion subset_union_right)
  have hbij : Bijective f := ⟨by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : ↥(A ∪ B) → X) hab))
    · exact False.elim (hdj.le_bot ⟨a.2, (congrArg (Subtype.val : ↥(A ∪ B) → X) hab) ▸ b.2⟩)
    · exact False.elim (hdj.le_bot ⟨b.2, (congrArg (Subtype.val : ↥(A ∪ B) → X) hab) ▸ a.2⟩)
    · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : ↥(A ∪ B) → X) hab)),
    fun ⟨x, hx⟩ ↦ hx.elim (fun h ↦ ⟨.inl ⟨x, h⟩, rfl⟩) fun h ↦ ⟨.inr ⟨x, h⟩, rfl⟩⟩
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen
    ((continuous_inclusion subset_union_left).sumElim (continuous_inclusion subset_union_right))
    ((hA.isOpenMap_inclusion subset_union_left).sumElim (hB.isOpenMap_inclusion subset_union_right))

private noncomputable def homeomorphSigmaOfDisjointOpen {ι : Type v} {X : Type u}
    [TopologicalSpace X] {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    (hdj : Pairwise (Disjoint on A)) : (Σ i, A i) ≃ₜ ↥(⋃ i, A i) := by
  let f : (Σ i, A i) → ↥(⋃ i, A i) := fun p ↦ Set.inclusion (subset_iUnion A p.1) p.2
  have hbij : Bijective f := ⟨fun ⟨i, x⟩ ⟨j, y⟩ hxy ↦ by
    have hval : (x : X) = (y : X) := congrArg Subtype.val hxy
    by_cases hij : i = j
    · subst hij; exact congrArg (Sigma.mk i) (Subtype.ext hval)
    · exact False.elim ((hdj hij).le_bot ⟨x.2, hval ▸ y.2⟩),
    fun ⟨x, hx⟩ ↦ let ⟨i, hxi⟩ := mem_iUnion.mp hx; ⟨⟨i, ⟨x, hxi⟩⟩, rfl⟩⟩
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i ↦ continuous_inclusion (subset_iUnion A i))
    (isOpenMap_sigma.mpr fun i ↦ (hA i).isOpenMap_inclusion (subset_iUnion A i))

private def homeomorphSigmaCongrRight {ι : Type v} {Y₁ : ι → Type u} {Y₂ : ι → Type*}
    [∀ i, TopologicalSpace (Y₁ i)] [∀ i, TopologicalSpace (Y₂ i)]
    (e : ∀ i, Y₁ i ≃ₜ Y₂ i) : (Σ i, Y₁ i) ≃ₜ Σ i, Y₂ i :=
  ⟨Equiv.sigmaCongrRight fun i ↦ (e i).toEquiv, Continuous.sigma_map fun i ↦ (e i).continuous,
    Continuous.sigma_map fun i ↦ (e i).symm.continuous⟩

private def homeomorphSigmaEquivProd (I : Type v) (X : Type u)
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace X] : (Σ _ : I, X) ≃ₜ I × X :=
  ⟨Equiv.sigmaEquivProd I X, continuous_sigma fun i ↦ Continuous.prodMk_right i,
    continuous_def.mpr fun S hS ↦ by
      rw [isOpen_sigma_iff] at hS
      have hpre : (Equiv.sigmaEquivProd I X).invFun ⁻¹' S =
          ⋃ i : I, ({i} : Set I) ×ˢ (Sigma.mk i ⁻¹' S) := by ext ⟨i, x⟩; simp
      exact hpre ▸ isOpen_iUnion fun i ↦ (isOpen_discrete {i}).prod (hS i)⟩

private noncomputable def homeomorphProdOfDisjointOpen {I : Type v} {X : Type u} {Y : Type*}
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace X] [TopologicalSpace Y]
    {A : I → Set X} (hA : ∀ i, IsOpen (A i)) (hdj : Pairwise (Disjoint on A))
    (e : ∀ i, A i ≃ₜ Y) : ↥(⋃ i, A i) ≃ₜ I × Y :=
  (homeomorphSigmaOfDisjointOpen hA hdj).symm.trans
    ((homeomorphSigmaCongrRight e).trans (homeomorphSigmaEquivProd I Y))

private lemma pairwise_disjoint_of_lt {ι : Type*} [LinearOrder ι] {α : Type*}
    {A : ι → Set α} (h : ∀ ⦃i j : ι⦄, i < j → Disjoint (A i) (A j)) :
    Pairwise (Disjoint on A) := fun _ _ hij ↦
  (lt_or_gt_of_ne hij).elim (fun hlt ↦ h hlt) fun hgt ↦ (h hgt).symm

private noncomputable def equivAleph0Out : (ℵ₀ : Cardinal.{u}).out ≃ ℕ :=
  (Cardinal.eq.mp (by rw [Cardinal.mk_out, Cardinal.mk_uLift, Cardinal.mk_nat,
    Cardinal.lift_aleph0])).some.trans Equiv.ulift

private theorem nonempty_equiv_nat_of_countable_infinite (α : Type*) [Countable α] [Infinite α] :
    Nonempty (ℕ ≃ α) :=
  ⟨Equiv.ulift.symm.trans (Cardinal.eq.mp (by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk α)).symm)).some⟩

end PrivateHelpers

/-! ### 1. General zero-dimensional self-similarity criteria -/

namespace TopologicalSpace
/-- In a nontrivial topological space whose nonempty clopen subsets are all homeomorphic to the
ambient space, a subset is a topological moiety if and only if it is clopen, nonempty, and
proper. -/
theorem isTopologicalMoiety_iff_isClopen_nonempty_ne_univ {X : Type u} [TopologicalSpace X]
    [Nontrivial X] (hclopen : ∀ U : Set X, IsClopen U → U.Nonempty → Nonempty (U ≃ₜ X))
    {M : Set X} :
    IsTopologicalMoiety M ↔ IsClopen M ∧ M.Nonempty ∧ M ≠ Set.univ := by
  have hneX : Nonempty X := inferInstance
  refine ⟨fun hM ↦ ⟨hM.isClopen, hM.nonempty_of_nonempty, hM.ne_univ_of_nonempty⟩, ?_⟩
  rintro ⟨hcl, hne, hne_univ⟩
  exact isTopologicalMoiety_iff.mpr
    ⟨hcl, hclopen M hcl hne, hclopen Mᶜ hcl.compl (nonempty_compl.mpr hne_univ)⟩
/-- Every nontrivial Hausdorff space possessing a basis of clopen sets in which every nonempty
clopen subspace is homeomorphic to the ambient space is homeoclastic. -/
theorem isHomeoclastic_of_clopen_homeomorph {X : Type u} [TopologicalSpace X] [Nontrivial X]
    [T2Space X] (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    (hclopen : ∀ U : Set X, IsClopen U → U.Nonempty → Nonempty (U ≃ₜ X)) :
    IsHomeoclastic X where
  nonempty := inferInstance
  t2Space := inferInstance
  eq_generateFrom_moieties := by
    let S : Set (Set X) := {M : Set X | IsTopologicalMoiety M}
    apply le_antisymm
      (le_generateFrom fun M hM ↦ (show IsTopologicalMoiety M from hM).isClopen.isOpen)
    conv_rhs => rw [hbasis.eq_generateFrom]
    refine le_generateFrom fun U hU ↦ ?_
    have hUcl : IsClopen U := hU
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact @isOpen_empty X (generateFrom S)
    · by_cases huniv : U = Set.univ
      · exact huniv ▸ GenerateOpen.univ
      · exact GenerateOpen.basic U
          ((isTopologicalMoiety_iff_isClopen_nonempty_ne_univ hclopen).mpr ⟨hUcl, hne, huniv⟩)
  homeomorph_or_homeomorph_of_clopen_partition := by
    intro A B hA hB _ hunion
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact (hunion ▸ mem_univ x).elim (fun hxA ↦ Or.inl (hclopen A hA ⟨x, hxA⟩))
      fun hxB ↦ Or.inr (hclopen B hB ⟨x, hxB⟩)
  clopen_homeomorph_iff_exists_moiety := by
    intro U hU
    refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨M, hMU, hM⟩ ↦ hclopen U hU (hM.nonempty_of_nonempty.mono hMU)⟩
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    let x : X := (e.symm a : X)
    let y : X := (e.symm b : X)
    have hxy : x ≠ y := fun h ↦ hab (e.symm.injective (Subtype.ext h))
    obtain ⟨V₁, _, hV₁, _, hxV₁, hyV₂, hdjV⟩ := t2_separation hxy
    obtain ⟨W, hWcl, hxW, hWV₁⟩ := hbasis.exists_subset_of_mem_open hxV₁ hV₁
    refine ⟨U ∩ W, inter_subset_left,
      (isTopologicalMoiety_iff_isClopen_nonempty_ne_univ hclopen).mpr ⟨hU.inter hWcl,
        ⟨x, (e.symm a).2, hxW⟩,
        fun huniv ↦ hdjV.notMem_of_mem_right hyV₂ (hWV₁ ((huniv ▸ mem_univ y).2))⟩⟩

/-- Every nontrivial Hausdorff space with a basis of clopen sets in which every nonempty clopen
subspace is homeomorphic to `X` and `ℕ × X` is homeomorphic to `X` is `ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0_of_nat_prod_homeomorph {X : Type u} [TopologicalSpace X]
    [Nontrivial X] [T2Space X] (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    (hclopen : ∀ U : Set X, IsClopen U → U.Nonempty → Nonempty (U ≃ₜ X))
    (hprod : Nonempty (ℕ × X ≃ₜ X)) :
    IsKappaHomeoclastic ℵ₀ X := by
  have hclast : IsHomeoclastic X := isHomeoclastic_of_clopen_homeomorph hbasis hclopen
  obtain ⟨e⟩ := hprod
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let A : ℕ → Set X := fun n ↦ e '' (({n} : Set ℕ) ×ˢ Set.univ)
  have hAdj : Pairwise (Disjoint on A) := fun m n hmn ↦ by
    have hdj0 : Disjoint (({m} : Set ℕ) ×ˢ (Set.univ : Set X))
        (({n} : Set ℕ) ×ˢ (Set.univ : Set X)) := by
      rw [Set.disjoint_left]
      rintro ⟨k, _⟩ ⟨hk₁, _⟩ ⟨hk₂, _⟩
      exact hmn (mem_singleton_iff.mp hk₁ ▸ mem_singleton_iff.mp hk₂)
    exact hdj0.image e.injective.injOn (subset_univ _) (subset_univ _)
  have hAcov : (⋃ n : ℕ, A n) = Set.univ := by
    ext x
    simp only [A, mem_iUnion, mem_image, mem_prod, mem_singleton_iff, mem_univ, and_true, iff_true]
    exact ⟨(e.symm x).1, e.symm x, rfl, e.apply_symm_apply x⟩
  have hAM : ∀ n : ℕ, IsTopologicalMoiety (A n) := fun n ↦ by
    have hcl0 : IsClopen (({n} : Set ℕ) ×ˢ (Set.univ : Set X)) :=
      (isClopen_discrete {n}).prod isClopen_univ
    have hcl : IsClopen (A n) := ⟨e.isClosed_image.mpr hcl0.1, e.isOpen_image.mpr hcl0.2⟩
    have hne : (A n).Nonempty := ⟨e (n, x₀), (n, x₀), ⟨rfl, mem_univ x₀⟩, rfl⟩
    have hne_univ : A n ≠ Set.univ := fun huniv ↦ by
      rcases (huniv ▸ mem_univ (e (n + 1, x₀))) with ⟨⟨k, _⟩, ⟨rfl, _⟩, heq⟩
      exact Nat.succ_ne_self k (congrArg Prod.fst (e.injective heq.symm))
    exact (isTopologicalMoiety_iff_isClopen_nonempty_ne_univ hclopen).mpr ⟨hcl, hne, hne_univ⟩
  let φ : (ℵ₀ : Cardinal.{u}).out ≃ ℕ := equivAleph0Out
  refine isKappaHomeoclastic_iff_indexed.mpr
    ⟨le_rfl, hclast, fun k ↦ A (φ k), fun i j hij ↦ hAdj (φ.injective.ne hij), ?_,
      fun k ↦ hAM (φ k)⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (hAcov ▸ mem_univ x)
  exact ⟨φ.symm n, by simpa using hxn⟩

/-- No compact topological space is `κ`-homeoclastic for any cardinal `κ`, since an infinite
partition into nonempty open sets cannot admit a finite subcover. -/
theorem not_isKappaHomeoclastic_of_compactSpace {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [CompactSpace X] : ¬ IsKappaHomeoclastic κ X := fun hX ↦ by
  obtain ⟨hκ, hclast, f, hdj, hcov, hM⟩ := isKappaHomeoclastic_iff_indexed.mp hX
  have hneX : Nonempty X := hclast.nonempty
  have hinf : Infinite κ.out := Cardinal.aleph0_le_mk_iff.mp (by rwa [Cardinal.mk_out])
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover f (fun i ↦ (hM i).isClopen.isOpen)
    (hcov ▸ Subset.rfl)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset t
  obtain ⟨x, hxj⟩ := (hM j).nonempty_of_nonempty
  obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact (hdj (fun h : i = j ↦ hj (h ▸ hit))).le_bot ⟨hxi, hxj⟩

end TopologicalSpace

namespace Homeomorph
section Aleph0Transport

private theorem isKappaHomeoclastic_aleph0_imp {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : IsKappaHomeoclastic ℵ₀ X) :
    IsKappaHomeoclastic ℵ₀ Y := by
  obtain ⟨_, hX, f, hdj, hcov, hM⟩ := isKappaHomeoclastic_iff_indexed.mp h
  let ψ : (ℵ₀ : Cardinal.{v}).out ≃ (ℵ₀ : Cardinal.{u}).out :=
    equivAleph0Out.trans equivAleph0Out.symm
  refine isKappaHomeoclastic_iff_indexed.mpr
    ⟨le_rfl, Homeomorph.isHomeoclastic e, fun j ↦ e '' f (ψ j), ?_, ?_,
      fun j ↦ (Homeomorph.isTopologicalMoiety_image e).mpr (hM (ψ j))⟩
  · intro j₁ j₂ hj
    exact (hdj (ψ.injective.ne hj)).image e.injective.injOn (subset_univ _) (subset_univ _)
  · ext y
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ (e.symm y))
    exact ⟨ψ.symm i, e.symm y, by simpa using hxi, e.apply_symm_apply y⟩

/-- Homeomorphic spaces across arbitrary universes are simultaneously `ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsKappaHomeoclastic ℵ₀ X ↔ IsKappaHomeoclastic ℵ₀ Y :=
  ⟨isKappaHomeoclastic_aleph0_imp e, isKappaHomeoclastic_aleph0_imp e.symm⟩

end Aleph0Transport
end Homeomorph

/-! ### 2. Rational numbers $\mathbb{Q}$ -/

namespace Rat

/-- On every open subset `U` of `ℚ`, the subspace topology coincides with the order topology
inherited from the linear order on `ℚ`. -/
theorem orderTopology_subtype_of_isOpen {U : Set ℚ} (hU : IsOpen U) : OrderTopology U := by
  refine induced_orderTopology' (Subtype.val : U → ℚ) (fun {_ _} ↦ Iff.rfl) ?_ ?_
  · intro a x hxa
    obtain ⟨l, u, ⟨hla, hau⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds a.2)
    obtain ⟨q, hmax, hqa⟩ := exists_between (max_lt hxa hla)
    exact ⟨⟨q, hsub ⟨lt_of_le_of_lt (le_max_right x l) hmax, hqa.trans hau⟩⟩, hqa,
      (le_max_left x l).trans hmax.le⟩
  · intro a x hax
    obtain ⟨l, u, ⟨hla, hau⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds a.2)
    obtain ⟨q, haq, hmin⟩ := exists_between (lt_min hax hau)
    exact ⟨⟨q, hsub ⟨hla.trans haq, lt_of_lt_of_le hmin (min_le_right x u)⟩⟩, haq,
      hmin.le.trans (min_le_left x u)⟩

/-- Every nonempty open subset `U` of `ℚ` is order-isomorphic to `ℚ`. -/
theorem nonempty_orderIso_of_isOpen {U : Set ℚ} (hU : IsOpen U) (hne : U.Nonempty) :
    Nonempty (U ≃o ℚ) := by
  have hneU : Nonempty U := hne.to_subtype
  have hnoMin : NoMinOrder U := ⟨fun a ↦ by
    obtain ⟨l, u, ⟨hla, hau⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds a.2)
    obtain ⟨q, hlq, hqa⟩ := exists_between hla
    exact ⟨⟨q, hsub ⟨hlq, hqa.trans hau⟩⟩, Subtype.mk_lt_mk.mpr hqa⟩⟩
  have hnoMax : NoMaxOrder U := ⟨fun a ↦ by
    obtain ⟨l, u, ⟨hla, hau⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds a.2)
    obtain ⟨q, haq, hqu⟩ := exists_between hau
    exact ⟨⟨q, hsub ⟨hla.trans haq, hqu⟩⟩, Subtype.mk_lt_mk.mpr haq⟩⟩
  have hdense : DenselyOrdered U := ⟨fun a b hab ↦ by
    obtain ⟨l, u, ⟨hla, hau⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds a.2)
    obtain ⟨q, haq, hmin⟩ := exists_between (lt_min (Subtype.coe_lt_coe.mpr hab) hau)
    exact ⟨⟨q, hsub ⟨hla.trans haq, lt_of_lt_of_le hmin (min_le_right b.1 u)⟩⟩,
      Subtype.mk_lt_mk.mpr haq, Subtype.mk_lt_mk.mpr (lt_of_lt_of_le hmin (min_le_left b.1 u))⟩⟩
  exact Order.iso_of_countable_dense U ℚ

/-- Every nonempty open subspace of `ℚ` is homeomorphic to `ℚ`. -/
theorem nonempty_homeomorph_of_isOpen {U : Set ℚ} (hU : IsOpen U) (hne : U.Nonempty) :
    Nonempty (U ≃ₜ ℚ) := by
  have hord : OrderTopology U := orderTopology_subtype_of_isOpen hU
  obtain ⟨e⟩ := nonempty_orderIso_of_isOpen hU hne
  exact ⟨e.toHomeomorph⟩

/-- Every nonempty clopen subspace of `ℚ` is homeomorphic to `ℚ`. -/
theorem nonempty_homeomorph_of_isClopen {U : Set ℚ} (hU : IsClopen U) (hne : U.Nonempty) :
    Nonempty (U ≃ₜ ℚ) :=
  nonempty_homeomorph_of_isOpen hU.isOpen hne

private lemma isOpen_rat_btwn (a b : ℝ) : IsOpen {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} := by
  have h₁ : IsOpen {q : ℚ | a < (q : ℝ)} := isOpen_iff_forall_mem_open.mpr fun q hq ↦ by
    obtain ⟨p, hap, hpq⟩ := exists_rat_btwn (show a < (q : ℝ) from hq)
    exact ⟨Set.Ioi p, fun x hx ↦ show a < (x : ℝ) from hap.trans (Rat.cast_lt.mpr hx),
      isOpen_Ioi, Rat.cast_lt.mp hpq⟩
  have h₂ : IsOpen {q : ℚ | (q : ℝ) < b} := isOpen_iff_forall_mem_open.mpr fun q hq ↦ by
    obtain ⟨p, hqp, hpb⟩ := exists_rat_btwn (show (q : ℝ) < b from hq)
    exact ⟨Set.Iio p, fun x hx ↦ show (x : ℝ) < b from (Rat.cast_lt.mpr hx).trans hpb,
      isOpen_Iio, Rat.cast_lt.mp hqp⟩
  exact h₁.inter h₂

/-- The product `ℕ × ℚ` (with discrete `ℕ`) is homeomorphic to `ℚ`. -/
theorem nonempty_nat_prod_homeomorph : Nonempty (ℕ × ℚ ≃ₜ ℚ) := by
  let A : ℤ → Set ℚ := fun z ↦
    {q : ℚ | (z : ℝ) + Real.sqrt 2 < (q : ℝ) ∧ (q : ℝ) < (z : ℝ) + 1 + Real.sqrt 2}
  have hAopen : ∀ z : ℤ, IsOpen (A z) := fun z ↦ isOpen_rat_btwn _ _
  have hAne : ∀ z : ℤ, (A z).Nonempty := fun z ↦ by
    obtain ⟨q, hq₁, hq₂⟩ :=
      exists_rat_btwn (show (z : ℝ) + Real.sqrt 2 < (z : ℝ) + 1 + Real.sqrt 2 by linarith)
    exact ⟨q, hq₁, hq₂⟩
  have hAdj : Pairwise (Disjoint on A) := pairwise_disjoint_of_lt fun z₁ z₂ hlt ↦ by
    rw [Set.disjoint_left]
    intro q hq₁ hq₂
    have hle : (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [hq₁.2, hq₂.1]
  have hAcov : (⋃ z : ℤ, A z) = Set.univ := by
    ext q
    simp only [A, mem_iUnion, Set.mem_ofPred_eq, mem_univ, iff_true]
    let z : ℤ := Int.floor ((q : ℝ) - Real.sqrt 2)
    have hle : (z : ℝ) ≤ (q : ℝ) - Real.sqrt 2 := Int.floor_le _
    have hne : (z : ℝ) ≠ (q : ℝ) - Real.sqrt 2 := fun heq ↦
      irrational_sqrt_two ⟨q - z, by push_cast; linarith⟩
    exact ⟨z, by linarith [lt_of_le_of_ne hle hne],
      by linarith [Int.lt_floor_add_one ((q : ℝ) - √2)]⟩
  let eZ : ∀ z : ℤ, A z ≃ₜ ℚ := fun z ↦
    Classical.choice (nonempty_homeomorph_of_isOpen (hAopen z) (hAne z))
  have eZQ : ℤ × ℚ ≃ₜ ℚ :=
    (homeomorphProdOfDisjointOpen hAopen hAdj eZ).symm.trans
      ((Homeomorph.setCongr hAcov).trans (Homeomorph.Set.univ ℚ))
  exact ⟨(Homeomorph.prodCongr Equiv.intEquivNat.symm.toHomeomorphOfDiscrete (.refl ℚ)).trans eZQ⟩

/-- A subset of `ℚ` is a topological moiety of `ℚ` if and only if it is clopen, nonempty, and not
equal to `Set.univ`. -/
theorem isTopologicalMoiety_iff {M : Set ℚ} :
    TopologicalSpace.IsTopologicalMoiety M ↔ IsClopen M ∧ M.Nonempty ∧ M ≠ Set.univ :=
  TopologicalSpace.isTopologicalMoiety_iff_isClopen_nonempty_ne_univ
    fun _ hU hne ↦ nonempty_homeomorph_of_isClopen hU hne

/-- The space `ℚ` of rational numbers is homeoclastic. -/
theorem isHomeoclastic : TopologicalSpace.IsHomeoclastic ℚ :=
  TopologicalSpace.isHomeoclastic_of_clopen_homeomorph isTopologicalBasis_isClopen
    fun _ hU hne ↦ nonempty_homeomorph_of_isClopen hU hne

attribute [instance] Rat.isHomeoclastic

/-- The space `ℚ` of rational numbers is `ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0 : TopologicalSpace.IsKappaHomeoclastic ℵ₀ ℚ :=
  TopologicalSpace.isKappaHomeoclastic_aleph0_of_nat_prod_homeomorph isTopologicalBasis_isClopen
    (fun _ hU hne ↦ nonempty_homeomorph_of_isClopen hU hne) nonempty_nat_prod_homeomorph

end Rat

/-! ### 3. Baire space $\mathbb{N}^{\mathbb{N}}$ -/

namespace PiNat
open _root_.PiNat

/-- Canonical homeomorphism between any word cylinder `PiNat.wordCylinder w` and the full sequence
space `ℕ → α`, forgetting the prefix `w` in the forward direction and prepending `w` in the inverse
direction. -/
@[expose]
def wordCylinderHomeomorph {α : Type*} [TopologicalSpace α] (w : List α) :
    wordCylinder w ≃ₜ (ℕ → α) where
  toFun y n := y.1 (w.length + n)
  invFun x := ⟨prependWord w x, prependWord_mem_wordCylinder w x⟩
  left_inv y := Subtype.ext (prependWord_eq_self (mem_wordCylinder_iff.mp y.2))
  right_inv x := funext fun n ↦ prependWord_apply_length_add w x n
  continuous_toFun := continuous_pi fun n ↦ (continuous_apply (w.length + n)).comp
    continuous_subtype_val
  continuous_invFun := (continuous_prependWord w).subtype_mk _

/-- Forward coordinate evaluation of `PiNat.wordCylinderHomeomorph`. -/
@[simp, grind =]
theorem wordCylinderHomeomorph_apply {α : Type*} [TopologicalSpace α] (w : List α)
    (y : wordCylinder w) (n : ℕ) :
    wordCylinderHomeomorph w y n = y.1 (w.length + n) := rfl

/-- Inverse evaluation of `PiNat.wordCylinderHomeomorph` via `PiNat.prependWord`. -/
@[simp, grind =]
theorem wordCylinderHomeomorph_symm_apply {α : Type*} [TopologicalSpace α] (w : List α)
    (x : ℕ → α) :
    ((wordCylinderHomeomorph w).symm x : ℕ → α) = prependWord w x := rfl

private theorem isTopologicalBasis_isClopen_piNat (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    TopologicalSpace.IsTopologicalBasis {U : Set (ℕ → A) | IsClopen U} :=
  (isTopologicalBasis_wordCylinder A).of_isOpen_of_subset (fun _ ↦ IsClopen.isOpen)
    (by rintro _ ⟨w, rfl⟩; exact isClopen_wordCylinder w)

private lemma eq_of_mem_wordCylinder_of_length_eq {α : Type*} {x : ℕ → α} {v w : List α}
    (hv : x ∈ wordCylinder v) (hw : x ∈ wordCylinder w) (hlen : v.length = w.length) :
    v = w :=
  (prefix_or_prefix_of_mem_wordCylinder hv hw).elim (fun hp ↦ hp.eq_of_length_le hlen.ge)
    fun hp ↦ (hp.eq_of_length_le hlen.le).symm

/-- Every nonempty open subset `U` of Baire space `ℕ → ℕ` can be partitioned into a `ℕ`-indexed
pairwise disjoint family of word cylinders `PiNat.wordCylinder (w n)`. -/
theorem exists_nat_wordCylinder_partition_of_isOpen {U : Set (ℕ → ℕ)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ w : ℕ → List ℕ,
      Pairwise (Disjoint on fun n ↦ PiNat.wordCylinder (w n)) ∧
        (⋃ n : ℕ, PiNat.wordCylinder (w n)) = U := by
  classical
  let M : Set (List ℕ) :=
    {s : List ℕ | wordCylinder s ⊆ U ∧ ∀ t : List ℕ, t <+: s → t ≠ s → ¬ wordCylinder t ⊆ U}
  have hcov_M : ∀ x ∈ U, ∃ s ∈ M, x ∈ wordCylinder s := fun x hx ↦ by
    obtain ⟨_, ⟨v, rfl⟩, hxv, hvU⟩ :=
      (isTopologicalBasis_wordCylinder ℕ).exists_subset_of_mem_open hx hU
    have hex : ∃ k : ℕ, wordCylinder (res x k).reverse ⊆ U :=
      ⟨v.length, by rwa [wordCylinder_reverse_res, cylinder_eq_wordCylinder hxv]⟩
    let k₀ := Nat.find hex
    let s := (res x k₀).reverse
    have hs_len : s.length = k₀ := by simp [s]
    have hxs : x ∈ wordCylinder s := by rw [wordCylinder_reverse_res]; exact self_mem_cylinder x k₀
    refine ⟨s, ⟨Nat.find_spec hex, fun t hts htne htU ↦ ?_⟩, hxs⟩
    have ht_lt : t.length < k₀ := lt_of_le_of_ne (hs_len ▸ hts.length_le) fun heq ↦
      htne (hts.eq_of_length_le (hs_len ▸ heq.ge))
    have hteq : t = (res x t.length).reverse :=
      eq_of_mem_wordCylinder_of_length_eq (hts.wordCylinder_subset hxs)
        (by rw [wordCylinder_reverse_res]; exact self_mem_cylinder x t.length) (by simp)
    exact Nat.find_min hex ht_lt (hteq ▸ htU)
  have hdj_M : M.PairwiseDisjoint wordCylinder := fun s₁ hs₁ s₂ hs₂ hne' ↦ by
    change Disjoint (wordCylinder s₁) (wordCylinder s₂)
    rw [disjoint_wordCylinder_iff]
    rintro (hp | hp)
    · exact hs₂.2 s₁ hp hne' hs₁.1
    · exact hs₁.2 s₂ hp hne'.symm hs₂.1
  have hunion_M : (⋃ s ∈ M, wordCylinder s) = U :=
    Subset.antisymm (iUnion₂_subset fun _ hs ↦ hs.1) fun x hx ↦
      let ⟨s, hsM, hxs⟩ := hcov_M x hx; mem_iUnion₂.mpr ⟨s, hsM, hxs⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨s₀, hs₀M, _⟩ := hcov_M x₀ hx₀
  by_cases hfin : Finite ↥M
  · have hMfin : M.Finite := Set.toFinite M
    let F' : Finset (List ℕ) := hMfin.toFinset.erase s₀
    let m : ℕ := F'.card
    let eFin : Fin m ≃ ↥F' := F'.equivFin.symm
    let w : ℕ → List ℕ := fun n ↦ if hn : n < m then (eFin ⟨n, hn⟩).1 else s₀ ++ [n - m]
    have hmem_e : ∀ i : Fin m, (eFin i).1 ∈ M ∧ (eFin i).1 ≠ s₀ := fun i ↦
      ⟨hMfin.mem_toFinset.mp (Finset.mem_of_mem_erase (eFin i).2),
        Finset.ne_of_mem_erase (eFin i).2⟩
    refine ⟨w, fun i j hij ↦ ?_, ?_⟩
    · change Disjoint (wordCylinder (w i)) (wordCylinder (w j))
      simp only [w]
      split_ifs with hi hj hj
      · exact hdj_M (hmem_e ⟨i, hi⟩).1 (hmem_e ⟨j, hj⟩).1 fun heq ↦
          hij (Fin.ext_iff.mp (eFin.injective (Subtype.ext heq)))
      · exact (hdj_M (hmem_e ⟨i, hi⟩).1 hs₀M (hmem_e ⟨i, hi⟩).2).mono_right
          (List.prefix_append s₀ [j - m]).wordCylinder_subset
      · exact (hdj_M hs₀M (hmem_e ⟨j, hj⟩).1 (hmem_e ⟨j, hj⟩).2.symm).mono_left
          (List.prefix_append s₀ [i - m]).wordCylinder_subset
      · rw [disjoint_wordCylinder_iff]
        rintro (hp | hp)
        · have heq := hp.eq_of_length_le (by simp)
          exact (show i - m ≠ j - m by omega) (by simpa using heq)
        · have heq := hp.eq_of_length_le (by simp)
          exact (show i - m ≠ j - m by omega) (by simpa using heq.symm)
    · rw [← hunion_M]
      ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨n, hxn⟩
        simp only [w] at hxn
        split_ifs at hxn with hn
        · exact ⟨(eFin ⟨n, hn⟩).1, (hmem_e ⟨n, hn⟩).1, hxn⟩
        · exact ⟨s₀, hs₀M, (List.prefix_append s₀ [n - m]).wordCylinder_subset hxn⟩
      · rintro ⟨s, hsM, hxs⟩
        by_cases hss₀ : s = s₀
        · subst hss₀
          obtain ⟨k, hxk⟩ := mem_iUnion.mp (iUnion_wordCylinder_append_singleton s ▸ hxs)
          exact ⟨m + k, by simpa [w, show ¬ m + k < m by omega] using hxk⟩
        · have hsF' : s ∈ F' := Finset.mem_erase.mpr ⟨hss₀, hMfin.mem_toFinset.mpr hsM⟩
          let idx : Fin m := eFin.symm ⟨s, hsF'⟩
          have heq : (eFin ⟨idx.1, idx.2⟩).1 = s :=
            congrArg Subtype.val (eFin.apply_symm_apply ⟨s, hsF'⟩)
          exact ⟨idx.1, by simpa [w, idx.2, heq] using hxs⟩
  · have hinf : Infinite ↥M := not_finite_iff_infinite.mp hfin
    obtain ⟨eNat⟩ := nonempty_equiv_nat_of_countable_infinite ↥M
    refine ⟨fun n ↦ (eNat n).1, fun i j hij ↦ hdj_M (eNat i).2 (eNat j).2 fun heq ↦
      hij (eNat.injective (Subtype.ext heq)), ?_⟩
    rw [← hunion_M]
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨n, hxn⟩ ↦ ⟨(eNat n).1, (eNat n).2, hxn⟩,
      fun ⟨s, hsM, hxs⟩ ↦ ⟨eNat.symm ⟨s, hsM⟩, by simpa using hxs⟩⟩

/-- Every nonempty open subspace of Baire space `ℕ → ℕ` is homeomorphic to `ℕ → ℕ`. -/
theorem nonempty_baire_homeomorph_of_isOpen {U : Set (ℕ → ℕ)} (hU : IsOpen U) (hne : U.Nonempty) :
    Nonempty (U ≃ₜ (ℕ → ℕ)) := by
  obtain ⟨w, hdj, hcov⟩ := exists_nat_wordCylinder_partition_of_isOpen hU hne
  exact ⟨(Homeomorph.setCongr hcov.symm).trans
    ((homeomorphProdOfDisjointOpen (fun n ↦ isOpen_wordCylinder (w n)) hdj
      fun n ↦ wordCylinderHomeomorph (w n)).trans (headTailHomeomorph ℕ))⟩

/-- Every nonempty clopen subspace of Baire space `ℕ → ℕ` is homeomorphic to `ℕ → ℕ`. -/
theorem nonempty_baire_homeomorph_of_isClopen {U : Set (ℕ → ℕ)} (hU : IsClopen U)
    (hne : U.Nonempty) :
    Nonempty (U ≃ₜ (ℕ → ℕ)) :=
  nonempty_baire_homeomorph_of_isOpen hU.isOpen hne

/-- A subset of Baire space `ℕ → ℕ` is a topological moiety if and only if it is clopen, nonempty,
and not equal to `Set.univ`. -/
theorem isTopologicalMoiety_baire_iff {M : Set (ℕ → ℕ)} :
    TopologicalSpace.IsTopologicalMoiety M ↔ IsClopen M ∧ M.Nonempty ∧ M ≠ Set.univ :=
  TopologicalSpace.isTopologicalMoiety_iff_isClopen_nonempty_ne_univ
    fun _ hU hne ↦ nonempty_baire_homeomorph_of_isClopen hU hne

/-- Baire space `ℕ → ℕ` is homeoclastic. -/
theorem isHomeoclastic_baire : TopologicalSpace.IsHomeoclastic (ℕ → ℕ) :=
  TopologicalSpace.isHomeoclastic_of_clopen_homeomorph (isTopologicalBasis_isClopen_piNat ℕ)
    fun _ hU hne ↦ nonempty_baire_homeomorph_of_isClopen hU hne

attribute [instance] PiNat.isHomeoclastic_baire

/-- Baire space `ℕ → ℕ` is `ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0_baire : TopologicalSpace.IsKappaHomeoclastic ℵ₀ (ℕ → ℕ) :=
  TopologicalSpace.isKappaHomeoclastic_aleph0_of_nat_prod_homeomorph
    (isTopologicalBasis_isClopen_piNat ℕ)
    (fun _ hU hne ↦ nonempty_baire_homeomorph_of_isClopen hU hne)
    ⟨headTailHomeomorph ℕ⟩

/-! ### 4. Cantor space, $\mathbb{N} \times 2^{\mathbb{N}}$, and punctured Cantor -/

/-- Every clopen subset `U` of Cantor space `ℕ → Bool` can be written as the union of a finite set
of binary word cylinders `PiNat.wordCylinder w` of a common uniform word length `k`. -/
theorem exists_finset_wordCylinder_eq_of_isClopen {U : Set (ℕ → Bool)} (hU : IsClopen U) :
    ∃ (k : ℕ) (S : Finset (List Bool)),
      (∀ w ∈ S, w.length = k) ∧ (⋃ w ∈ S, PiNat.wordCylinder w) = U := by
  classical
  have hcov : ∀ x : U, ∃ v : List Bool, x.1 ∈ wordCylinder v ∧ wordCylinder v ⊆ U := fun x ↦ by
    obtain ⟨_, ⟨v, rfl⟩, hxv, hvU⟩ :=
      (isTopologicalBasis_wordCylinder Bool).exists_subset_of_mem_open x.2 hU.isOpen
    exact ⟨v, hxv, hvU⟩
  choose v hv_mem hv_sub using hcov
  obtain ⟨t, ht⟩ := hU.isClosed.isCompact.elim_finite_subcover (fun x : U ↦ wordCylinder (v x))
    (fun x ↦ isOpen_wordCylinder (v x))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hv_mem ⟨x, hx⟩⟩)
  let F₀ : Finset (List Bool) := t.image v
  let k : ℕ := F₀.sup List.length
  let Wk : Finset (List Bool) := Finset.univ.image fun f : Fin k → Bool ↦ List.ofFn f
  let S : Finset (List Bool) := Wk.filter fun w ↦ wordCylinder w ⊆ U
  refine ⟨k, S, fun w hw ↦ ?_,
    Subset.antisymm (iUnion₂_subset fun _ hw ↦ (Finset.mem_filter.mp hw).2) ?_⟩
  · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_filter w hw)
    simp
  · intro x hx
    obtain ⟨u, hut, hxu⟩ := mem_iUnion₂.mp (ht hx)
    have hvlen : (v u).length ≤ k :=
      Finset.le_sup (f := List.length) (Finset.mem_image_of_mem v hut)
    let w : List Bool := List.ofFn fun i : Fin k ↦ x i
    have hwWk : w ∈ Wk := Finset.mem_image.mpr ⟨fun i ↦ x i, Finset.mem_univ _, rfl⟩
    have hxw : x ∈ wordCylinder w := mem_wordCylinder_iff.mpr fun i hi ↦ by simp [w]
    have hwlen : w.length = k := by simp [w]
    have hpre : v u <+: w := (prefix_or_prefix_of_mem_wordCylinder hxu hxw).elim id fun hp ↦ by
      rw [hp.eq_of_length_le (hwlen ▸ hvlen)]
    exact mem_iUnion₂.mpr ⟨w,
      Finset.mem_filter.mpr ⟨hwWk, hpre.wordCylinder_subset.trans (hv_sub u)⟩, hxw⟩

/-- Every nonempty clopen subspace of Cantor space `ℕ → Bool` is homeomorphic to `ℕ → Bool`. -/
theorem nonempty_cantor_homeomorph_of_isClopen {U : Set (ℕ → Bool)} (hU : IsClopen U)
    (hne : U.Nonempty) :
    Nonempty (U ≃ₜ (ℕ → Bool)) := by
  have hcomp : CompactSpace U := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  have hneU : Nonempty U := hne.to_subtype
  refine TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated U fun x hx ↦ ?_
  have himg : IsOpen ((Subtype.val : U → (ℕ → Bool)) '' ({x} : Set U)) :=
    hU.isOpen.isOpenMap_subtype_val _ hx
  rw [image_singleton] at himg
  exact TopologicalSpace.not_isOpen_singleton_nat_bool x.1 himg

/-- A subset of Cantor space `ℕ → Bool` is a topological moiety if and only if it is clopen,
nonempty, and not equal to `Set.univ`. -/
theorem isTopologicalMoiety_cantor_iff {M : Set (ℕ → Bool)} :
    TopologicalSpace.IsTopologicalMoiety M ↔ IsClopen M ∧ M.Nonempty ∧ M ≠ Set.univ :=
  TopologicalSpace.isTopologicalMoiety_iff_isClopen_nonempty_ne_univ
    fun _ hU hne ↦ nonempty_cantor_homeomorph_of_isClopen hU hne

/-- Cantor space `ℕ → Bool` is homeoclastic. -/
theorem isHomeoclastic_cantor : TopologicalSpace.IsHomeoclastic (ℕ → Bool) :=
  TopologicalSpace.isHomeoclastic_of_clopen_homeomorph (isTopologicalBasis_isClopen_piNat Bool)
    fun _ hU hne ↦ nonempty_cantor_homeomorph_of_isClopen hU hne

attribute [instance] PiNat.isHomeoclastic_cantor

/-- Cantor space `ℕ → Bool` is not `κ`-homeoclastic for any cardinal `κ` (in particular, it is not
`ℵ₀`-homeoclastic). -/
theorem not_isKappaHomeoclastic_cantor {κ : Cardinal.{0}} :
    ¬ TopologicalSpace.IsKappaHomeoclastic κ (ℕ → Bool) :=
  TopologicalSpace.not_isKappaHomeoclastic_of_compactSpace

/-- The product `ℕ × (ℕ → Bool)` of the discrete natural numbers with Cantor space is
`ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0_nat_prod_cantor :
    TopologicalSpace.IsKappaHomeoclastic ℵ₀ (ℕ × (ℕ → Bool)) := by
  have h := TopologicalSpace.isKappaHomeoclastic_prod_of_discrete (I := ℕ) (X := ℕ → Bool)
    (isTopologicalBasis_isClopen_piNat Bool)
    (fun _ hU hne ↦ nonempty_cantor_homeomorph_of_isClopen hU hne) ?_
  · rwa [Cardinal.mk_nat] at h
  · intro S hS
    rw [Cardinal.mk_nat] at hS
    refine ⟨fun e ↦ ?_⟩
    have hfinJ : Finite ↥S := Cardinal.lt_aleph0_iff_finite.mp hS
    have hcompNX : CompactSpace (ℕ × (ℕ → Bool)) := e.compactSpace
    have hsurj : Surjective (Prod.fst : ℕ × (ℕ → Bool) → ℕ) := fun n ↦ ⟨(n, fun _ ↦ false), rfl⟩
    have hcompN : IsCompact (Set.univ : Set ℕ) :=
      hsurj.range_eq ▸ isCompact_range continuous_fst
    exact Set.infinite_univ hcompN.finite_of_discrete

/-- The product `ℕ × (ℕ → Bool)` of discrete `ℕ` with Cantor space is homeoclastic. -/
theorem isHomeoclastic_nat_prod_cantor : TopologicalSpace.IsHomeoclastic (ℕ × (ℕ → Bool)) :=
  isKappaHomeoclastic_aleph0_nat_prod_cantor.isHomeoclastic

attribute [instance] PiNat.isHomeoclastic_nat_prod_cantor

/-- For every point `x` in Cantor space `ℕ → Bool`, the punctured space `{y : ℕ → Bool // y ≠ x}`
is homeomorphic to `ℕ × (ℕ → Bool)` via decomposition into word cylinders indexed by the first
coordinate of disagreement with `x`. -/
noncomputable def puncturedCantorHomeomorph (x : ℕ → Bool) :
    {y : ℕ → Bool // y ≠ x} ≃ₜ ℕ × (ℕ → Bool) := by
  let w : ℕ → List Bool := fun n ↦ List.ofFn (fun i : Fin n ↦ x i) ++ [!x n]
  have hwn_last : ∀ n : ℕ, ∀ hn : n < (w n).length, (w n)[n]'hn = !x n := fun n hn ↦ by
    have hle : (List.ofFn fun i : Fin n ↦ x i).length ≤ n := by simp
    simp only [w, List.getElem_append_right hle]
    simp
  have hdj : Pairwise (Disjoint on fun n ↦ wordCylinder (w n)) :=
    pairwise_disjoint_of_lt fun m n hmn ↦ by
      rw [disjoint_wordCylinder_iff]
      rintro (hp | hp)
      · have hlen_m : m < (w m).length := by simp [w]
        have hlen_n : m < (w n).length := by simp [w]; omega
        have hget := hp.getElem hlen_m
        have hwn : (w n)[m]'hlen_n = x m := by
          simp only [w]
          rw [List.getElem_append_left (by simp [hmn]), List.getElem_ofFn]
        rw [hwn_last m hlen_m, hwn] at hget
        cases x m <;> simp at hget
      · have hle := hp.length_le
        simp only [w, List.length_append, List.length_ofFn, List.length_singleton] at hle
        omega
  have hcov : (⋃ n : ℕ, wordCylinder (w n)) = {y : ℕ → Bool | y ≠ x} := by
    classical
    ext y
    simp only [mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hyn⟩ rfl
      have hn : n < (w n).length := by simp [w]
      have hval := mem_wordCylinder_iff.mp hyn n hn
      rw [hwn_last n hn] at hval
      cases y n <;> simp at hval
    · intro hyx
      have hex : ∃ k : ℕ, y k ≠ x k := Function.ne_iff.mp hyx
      let n := Nat.find hex
      refine ⟨n, mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
      have hi' : i ≤ n := by
        simp only [w, List.length_append, List.length_ofFn, List.length_singleton] at hi
        omega
      rcases lt_or_eq_of_le hi' with hlt | heq
      · simp only [w]
        rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
        exact not_not.mp (Nat.find_min hex hlt)
      · have hne_n : y n ≠ x n := Nat.find_spec hex
        have hget : (w n)[i]'hi = !x n := by cases heq; exact hwn_last n hi
        rw [hget, heq]
        cases hy : y n <;> cases hx : x n <;> simp_all
  exact (Homeomorph.setCongr hcov.symm).trans
    (homeomorphProdOfDisjointOpen (fun n ↦ isOpen_wordCylinder (w n)) hdj
      fun n ↦ wordCylinderHomeomorph (w n))

end PiNat

/-! ### 5. Ordinal $\omega^2$ and $\mathbb{N} \times \alpha(\mathbb{N})$ -/

namespace Ordinal
open _root_.Ordinal

private lemma omega0_mul_natCast_lt_sq (k : ℕ) :
    Ordinal.omega0.{u} * (k : Ordinal.{u}) < Ordinal.omega0.{u} ^ 2 := by
  rw [sq]
  exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr (Ordinal.natCast_lt_omega0 k)

private noncomputable def iccShiftOmega0HomeomorphOnePoint (c : Ordinal.{u})
    (hc : c + Ordinal.omega0.{u} < Ordinal.omega0.{u} ^ 2) :
    {x : Set.Iio (Ordinal.omega0.{u} ^ 2) // c ≤ x.1 ∧ x.1 ≤ c + Ordinal.omega0.{u}} ≃ₜ
      OnePoint ℕ := by
  let S : Set (Set.Iio (Ordinal.omega0.{u} ^ 2)) :=
    {x | c ≤ x.1 ∧ x.1 ≤ c + Ordinal.omega0.{u}}
  have hordS : Set.OrdConnected S :=
    ⟨fun _ ha _ hb _ hx ↦
      ⟨ha.1.trans (Subtype.coe_le_coe.mpr hx.1), (Subtype.coe_le_coe.mpr hx.2).trans hb.2⟩⟩
  let eOrd : Set.Iic Ordinal.omega0.{u} ≃o S :=
    { toFun := fun y ↦ ⟨⟨c + y.1, ((add_le_add_iff_left c).mpr y.2).trans_lt hc⟩,
        le_self_add, (add_le_add_iff_left c).mpr y.2⟩
      invFun := fun z ↦ ⟨z.1.1 - c, mem_Iic.mpr <| by
        rw [← add_le_add_iff_left c, Ordinal.add_sub_cancel_of_le z.2.1]; exact z.2.2⟩
      left_inv := fun y ↦ Subtype.ext (Ordinal.add_sub_cancel c y.1)
      right_inv := fun z ↦ Subtype.ext (Subtype.ext (Ordinal.add_sub_cancel_of_le z.2.1))
      map_rel_iff' := fun {y₁ y₂} ↦ by
        change c + y₁.1 ≤ c + y₂.1 ↔ y₁ ≤ y₂
        exact (add_le_add_iff_left c).trans Subtype.coe_le_coe }
  exact eOrd.toHomeomorph.symm.trans onePointNatHomeomorphIicOmega0.symm

/-- Canonical homeomorphism `Set.Iio (Ordinal.omega0 ^ 2) ≃ₜ ℕ × OnePoint ℕ` decomposing the
ordinal space $\omega^2$ into the clopen initial block $[0, \omega]$ and successor blocks
$(\omega \cdot (n + 1), \omega \cdot (n + 2)]$, each homeomorphic to `OnePoint ℕ`. -/
noncomputable def iioOmega0SqHomeomorphNatProdOnePoint :
    Set.Iio (Ordinal.omega0.{u} ^ 2) ≃ₜ ℕ × OnePoint ℕ := by
  let c : ℕ → Ordinal.{u}
    | 0 => 0
    | n + 1 => Ordinal.omega0.{u} * ((n : Ordinal.{u}) + 1) + 1
  have hc_top : ∀ n : ℕ, c n + Ordinal.omega0.{u} =
      Ordinal.omega0.{u} * ((n : Ordinal.{u}) + 1) := by
    rintro (_ | n)
    · simp [c]
    · have h1 : (1 : Ordinal.{u}) + Ordinal.omega0.{u} = Ordinal.omega0.{u} := by simp
      change (Ordinal.omega0.{u} * ((n : Ordinal.{u}) + 1) + 1) + Ordinal.omega0.{u} =
        Ordinal.omega0.{u} * (((n + 1 : ℕ) : Ordinal.{u}) + 1)
      rw [add_assoc, h1, Nat.cast_add, Nat.cast_one, ← mul_add_one]
  let B : ℕ → Set (Set.Iio (Ordinal.omega0.{u} ^ 2)) :=
    fun n ↦ {x | c n ≤ x.1 ∧ x.1 ≤ c n + Ordinal.omega0.{u}}
  have hB_open : ∀ n : ℕ, IsOpen (B n) := by
    rintro (_ | n)
    · have heq : B 0 = (Subtype.val : Set.Iio (Ordinal.omega0.{u} ^ 2) → Ordinal.{u}) ⁻¹'
          Set.Iic Ordinal.omega0.{u} := by ext x; simp [B, c]
      exact heq ▸ (isOpen_Iic_ordinal Ordinal.omega0.{u}).preimage continuous_subtype_val
    · have heq : B (n + 1) = (Subtype.val : Set.Iio (Ordinal.omega0.{u} ^ 2) → Ordinal.{u}) ⁻¹'
          (Set.Ioi (Ordinal.omega0.{u} * ((n : Ordinal.{u}) + 1)) ∩
            Set.Iic (c (n + 1) + Ordinal.omega0.{u})) := by ext x; simp [B, c, Order.add_one_le_iff]
      exact heq ▸ (isOpen_Ioi.inter (isOpen_Iic_ordinal _)).preimage continuous_subtype_val
  have hB_dj : Pairwise (Disjoint on B) := pairwise_disjoint_of_lt fun i j hij ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hij).ne'
    have him : (i : Ordinal.{u}) + 1 ≤ (m : Ordinal.{u}) + 1 :=
      by exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ hij) 1
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hle₁ : x.1 ≤ Ordinal.omega0.{u} * ((i : Ordinal.{u}) + 1) := hc_top i ▸ hxi.2
    exact (lt_of_le_of_lt (hle₁.trans (mul_le_mul_right him _))
      (Order.add_one_le_iff.mp hxj.1)).false
  have hB_cov : (⋃ n : ℕ, B n) = Set.univ := by
    classical
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    have hx_mul : x.1 < Ordinal.omega0.{u} * Ordinal.omega0.{u} := by simpa [sq] using x.2
    obtain ⟨a, ha_lt, hxa⟩ := ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).lt_iff_exists_lt
      Ordinal.isSuccLimit_omega0).mp hx_mul
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha_lt
    have hex : ∃ n : ℕ, x.1 ≤ c n + Ordinal.omega0.{u} := ⟨k, by
      rw [hc_top]; exact hxa.le.trans (mul_le_mul_right (le_add_of_nonneg_right zero_le_one) _)⟩
    set n₀ := Nat.find hex
    have hspec : x.1 ≤ c n₀ + Ordinal.omega0.{u} := Nat.find_spec hex
    rcases eq_zero_or_pos n₀ with h0 | hpos
    · exact ⟨0, show (0 : Ordinal.{u}) ≤ x.1 from zero_le, h0 ▸ hspec⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hgt : c m + Ordinal.omega0.{u} < x.1 := not_le.mp (Nat.find_min hex (by omega))
      rw [hc_top m] at hgt
      exact ⟨m + 1, Order.add_one_le_iff.mpr hgt, by simpa [hm] using hspec⟩
  have hc_lt : ∀ n : ℕ, c n + Ordinal.omega0.{u} < Ordinal.omega0.{u} ^ 2 := fun n ↦ by
    rw [hc_top]; simpa [Nat.cast_add, Nat.cast_one] using omega0_mul_natCast_lt_sq.{u} (n + 1)
  exact (Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr hB_cov.symm).trans
    (homeomorphProdOfDisjointOpen hB_open hB_dj
      fun n ↦ iccShiftOmega0HomeomorphOnePoint (c n) (hc_lt n)))

/-- The ordinal space $\omega^2$ (`Set.Iio (Ordinal.omega0 ^ 2)`) is homeomorphic to
`ℕ × ({0} ∪ {1 / (n + 1) | n : ℕ})` in `ℝ`. -/
theorem nonempty_iio_omega0_sq_homeomorph_nat_prod_harmonic :
    Nonempty (Set.Iio (Ordinal.omega0.{u} ^ 2) ≃ₜ
      ℕ × ↥(({0} : Set ℝ) ∪ Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) := by
  let H : Set ℝ := ({0} : Set ℝ) ∪ Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  let f : OnePoint ℕ → H := fun p ↦ p.elim ⟨0, Or.inl rfl⟩
    fun n : ℕ ↦ ⟨(1 : ℝ) / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ hp
      have hval : (f p₁ : ℝ) = (f p₂ : ℝ) := congrArg Subtype.val hp
      induction p₁ using OnePoint.rec with
      | infty =>
        induction p₂ using OnePoint.rec with
        | infty => rfl
        | coe n₂ => dsimp [f] at hval; linarith [show (0 : ℝ) < 1 / ((n₂ : ℝ) + 1) by positivity]
      | coe n₁ =>
        induction p₂ using OnePoint.rec with
        | infty => dsimp [f] at hval; linarith [show (0 : ℝ) < 1 / ((n₁ : ℝ) + 1) by positivity]
        | coe n₂ =>
          dsimp [f] at hval
          have hpos₁ : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
          have hpos₂ : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
          rw [div_eq_div_iff hpos₁.ne' hpos₂.ne'] at hval
          exact congrArg OnePoint.some (Nat.cast_injective (R := ℝ) (by linarith))
    · rintro ⟨_, rfl | ⟨n, rfl⟩⟩
      · exact ⟨∞, rfl⟩
      · exact ⟨(n : OnePoint ℕ), rfl⟩
  have hf_cont : Continuous f := by
    rw [OnePoint.continuous_iff_from_nat, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let eH : OnePoint ℕ ≃ₜ H :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  exact ⟨iioOmega0SqHomeomorphNatProdOnePoint.trans (Homeomorph.prodCongr (.refl ℕ) eH)⟩

end Ordinal

namespace TopologicalSpace

section NatProdOnePoint

private lemma isOpen_singleton_coe_onePoint (k : ℕ) :
    IsOpen ({(k : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  rw [← image_singleton, OnePoint.isOpen_image_coe]
  exact isOpen_discrete {k}

private lemma not_isOpen_singleton_infty_onePoint :
    ¬ IsOpen ({(∞ : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  intro hopen
  have hcomp := ((OnePoint.isOpen_iff_of_mem rfl).mp hopen).2
  rw [OnePoint.coe_preimage_infty, compl_empty] at hcomp
  exact Set.infinite_univ hcomp.finite_of_discrete

private lemma isOpen_singleton_nat_prod_onePoint_iff (n : ℕ) (p : OnePoint ℕ) :
    IsOpen ({(n, p)} : Set (ℕ × OnePoint ℕ)) ↔ p ≠ ∞ := by
  refine ⟨fun hopen hp ↦ ?_, fun hp ↦ ?_⟩
  · subst hp
    have hpre : Prod.mk n ⁻¹' ({(n, (∞ : OnePoint ℕ))} : Set (ℕ × OnePoint ℕ)) = {∞} := by
      ext q; simp
    exact not_isOpen_singleton_infty_onePoint (hpre ▸ hopen.preimage (Continuous.prodMk_right n))
  · obtain ⟨k, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    have heq : ({(n, (k : OnePoint ℕ))} : Set (ℕ × OnePoint ℕ)) = ({n} : Set ℕ) ×ˢ {↑k} := by
      ext ⟨m, q⟩; simp
    exact heq ▸ (isOpen_discrete {n}).prod (isOpen_singleton_coe_onePoint k)

private noncomputable def clopenInftyOnePointHomeomorph {C : Set (OnePoint ℕ)}
    (hC : IsClopen C) (hinf : (∞ : OnePoint ℕ) ∈ C) :
    C ≃ₜ OnePoint ℕ := by
  have hcompC : CompactSpace C := isCompact_iff_compactSpace.mp hC.isClosed.isCompact
  let S : Set ℕ := ((↑) : ℕ → OnePoint ℕ) ⁻¹' C
  have hSc_fin : Sᶜ.Finite := ((OnePoint.isOpen_iff_of_mem hinf).mp hC.isOpen).2.finite_of_discrete
  have hS_inf : S.Infinite := fun hfin ↦ Set.infinite_univ (by simpa using hfin.union hSc_fin)
  have hinf_sub : Infinite ↥S := hS_inf.to_subtype
  let eNat : ℕ ≃ ↥S := Classical.choice (nonempty_equiv_nat_of_countable_infinite ↥S)
  let g : ↥S → C := fun s ↦ ⟨(s.1 : OnePoint ℕ), s.2⟩
  have hg_inj : Injective g := fun _ _ h ↦
    Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h))
  have hg_cont : Continuous g :=
    (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
  have hg_open : IsOpenMap g := fun V _ ↦ by
    rw [← biUnion_of_singleton V, image_iUnion₂]
    refine isOpen_biUnion fun s _ ↦ ?_
    rw [image_singleton]
    have heq : ({g s} : Set C) = (Subtype.val : C → OnePoint ℕ) ⁻¹' {(s.1 : OnePoint ℕ)} := by
      ext z; simp [g, Subtype.ext_iff]
    exact heq ▸ (isOpen_singleton_coe_onePoint s.1).preimage continuous_subtype_val
  have hg_emb : Topology.IsEmbedding g :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cont hg_inj hg_open).isEmbedding
  have hrange : Set.range g = ({⟨∞, hinf⟩} : Set C)ᶜ := by
    ext ⟨p, hp⟩
    simp only [g, mem_range, mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]
    induction p using OnePoint.rec with
    | infty => simp
    | coe k => exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨⟨k, hp⟩, rfl⟩⟩
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq ⟨∞, hinf⟩ g hg_emb hrange).symm.trans
    (Homeomorph.onePointCongr eNat.symm.toHomeomorphOfDiscrete)

private noncomputable def onePointSumUnitHomeomorph : Unit ⊕ OnePoint ℕ ≃ₜ OnePoint ℕ := by
  let A : Set (OnePoint ℕ) := {((0 : ℕ) : OnePoint ℕ)}
  have hAcl : IsClopen A := ⟨isClosed_singleton, isOpen_singleton_coe_onePoint 0⟩
  have eA : Unit ≃ₜ ↥A :=
    (Equiv.ofBijective (fun _ ↦ (⟨((0 : ℕ) : OnePoint ℕ), rfl⟩ : ↥A))
      ⟨fun _ _ _ ↦ rfl, fun ⟨_, hx⟩ ↦ ⟨(), Subtype.ext hx.symm⟩⟩).toHomeomorphOfDiscrete
  exact (Homeomorph.sumCongr eA (clopenInftyOnePointHomeomorph hAcl.compl (by simp [A])).symm).trans
    ((homeomorphDisjointOpenUnion hAcl.isOpen hAcl.compl.isOpen disjoint_compl_right).trans
      ((Homeomorph.setCongr (union_compl_self A)).trans (Homeomorph.Set.univ _)))

/-- A clopen subspace `U` of `ℕ × OnePoint ℕ` is homeomorphic to `ℕ × OnePoint ℕ` if and only if
`U` contains `(n, ∞)` for infinitely many `n : ℕ`. -/
theorem nonempty_homeomorph_nat_prod_onePoint_iff {U : Set (ℕ × OnePoint ℕ)} (hU : IsClopen U) :
    Nonempty (U ≃ₜ ℕ × OnePoint ℕ) ↔ {n : ℕ | (n, (∞ : OnePoint ℕ)) ∈ U}.Infinite := by
  let S : Set ℕ := {n : ℕ | (n, (∞ : OnePoint ℕ)) ∈ U}
  have hiso_U : ∀ u : U, IsOpen ({u} : Set U) ↔ u.1.2 ≠ ∞ := fun u ↦ by
    refine ⟨fun hu ↦ ?_, fun hne ↦ ?_⟩
    · have himg := hU.isOpen.isOpenMap_subtype_val _ hu
      rw [image_singleton] at himg
      exact (isOpen_singleton_nat_prod_onePoint_iff u.1.1 u.1.2).mp himg
    · have heq : ({u} : Set U) = (Subtype.val : U → ℕ × OnePoint ℕ) ⁻¹' {u.1} := by
        ext z; simp [Subtype.ext_iff]
      exact heq ▸ ((isOpen_singleton_nat_prod_onePoint_iff u.1.1 u.1.2).mpr hne).preimage
        continuous_subtype_val
  constructor
  · rintro ⟨e⟩
    let nonIsoU : Set U := {u : U | ¬ IsOpen ({u} : Set U)}
    let nonIsoY : Set (ℕ × OnePoint ℕ) := {y | ¬ IsOpen ({y} : Set (ℕ × OnePoint ℕ))}
    have hinjY : Injective (fun n : ℕ ↦ (⟨(n, ∞),
        by simp [nonIsoY, isOpen_singleton_nat_prod_onePoint_iff]⟩ : nonIsoY)) :=
      fun _ _ h ↦ congrArg (fun z : nonIsoY ↦ z.1.1) h
    have hinfY : Infinite nonIsoY := Infinite.of_injective _ hinjY
    let φ : nonIsoY → nonIsoU := fun y ↦ ⟨e.symm y.1, fun hopen ↦ y.2 <| by
      have himg := e.isOpenMap _ hopen
      rwa [image_singleton, e.apply_symm_apply] at himg⟩
    have hinfU : Infinite nonIsoU :=
      Infinite.of_injective φ fun _ _ h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h))
    let π : nonIsoU → ↥S := fun u ↦
      have hinf_eq : u.1.1.2 = ∞ := not_ne_iff.mp ((not_congr (hiso_U u.1)).mp u.2)
      ⟨u.1.1.1, by have hmem : (u.1.1.1, u.1.1.2) ∈ U := u.1.2; rwa [hinf_eq] at hmem⟩
    have hπ_inj : Injective π := fun u₁ u₂ h ↦ by
      have hfst : u₁.1.1.1 = u₂.1.1.1 := congrArg Subtype.val h
      have hsnd₁ : u₁.1.1.2 = ∞ := not_ne_iff.mp ((not_congr (hiso_U u₁.1)).mp u₁.2)
      have hsnd₂ : u₂.1.1.2 = ∞ := not_ne_iff.mp ((not_congr (hiso_U u₂.1)).mp u₂.2)
      exact Subtype.ext (Subtype.ext (Prod.ext hfst (hsnd₁.trans hsnd₂.symm)))
    exact Set.infinite_coe_iff.mp (Infinite.of_injective π hπ_inj)
  · intro hS_inf
    classical
    let Ulim : Set (ℕ × OnePoint ℕ) := U ∩ (S ×ˢ Set.univ)
    let Uiso : Set (ℕ × OnePoint ℕ) := U ∩ (Sᶜ ×ˢ Set.univ)
    have hUlim_open : IsOpen Ulim := hU.isOpen.inter ((isOpen_discrete S).prod isOpen_univ)
    have hUiso_open : IsOpen Uiso := hU.isOpen.inter ((isOpen_discrete Sᶜ).prod isOpen_univ)
    have hdj_split : Disjoint Uiso Ulim :=
      Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, hnSc, _⟩ ⟨_, hnS, _⟩ ↦ hnSc hnS
    have hunion_split : Uiso ∪ Ulim = U := by
      ext ⟨n, p⟩
      simp only [Uiso, Ulim, mem_union, mem_inter_iff, mem_prod, mem_compl_iff, mem_univ, and_true]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hUmem ↦ if hn : n ∈ S then Or.inr ⟨hUmem, hn⟩ else Or.inl ⟨hUmem, hn⟩⟩
    have eSplit : ↥U ≃ₜ ↥Uiso ⊕ ↥Ulim :=
      (Homeomorph.setCongr hunion_split.symm).trans
        (homeomorphDisjointOpenUnion hUiso_open hUlim_open hdj_split).symm
    let slice : ∀ s : ↥S, Set (ℕ × OnePoint ℕ) := fun s ↦ ({s.1} : Set ℕ) ×ˢ (Prod.mk s.1 ⁻¹' U)
    have hslice_open : ∀ s : ↥S, IsOpen (slice s) := fun s ↦
      (isOpen_discrete {s.1}).prod (hU.isOpen.preimage (Continuous.prodMk_right s.1))
    have hslice_dj : Pairwise (Disjoint on slice) := fun _ _ hs ↦
      Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨hn₁, _⟩ ⟨hn₂, _⟩ ↦
        hs (Subtype.ext (mem_singleton_iff.mp hn₁ ▸ mem_singleton_iff.mp hn₂))
    have hslice_cov : (⋃ s : ↥S, slice s) = Ulim := by
      ext ⟨n, p⟩
      simp only [slice, Ulim, mem_iUnion, mem_prod, mem_singleton_iff, mem_preimage,
        mem_inter_iff, mem_univ, and_true]
      exact ⟨fun ⟨s, hns, hpU⟩ ↦ ⟨hns ▸ hpU, hns ▸ s.2⟩, fun ⟨hpU, hnS⟩ ↦ ⟨⟨n, hnS⟩, rfl, hpU⟩⟩
    let eSlice : ∀ s : ↥S, slice s ≃ₜ OnePoint ℕ := fun s ↦
      let eSing : ↥(slice s) ≃ₜ ↥(Prod.mk s.1 ⁻¹' U) :=
        { toFun := fun z ↦ ⟨z.1.2, mem_singleton_iff.mp z.2.1 ▸ z.2.2⟩
          invFun := fun q ↦ ⟨(s.1, q.1), ⟨rfl, q.2⟩⟩
          left_inv := fun ⟨⟨_, _⟩, ⟨hn, _⟩⟩ ↦ by cases hn; rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
          continuous_invFun :=
            ((Continuous.prodMk_right s.1).comp continuous_subtype_val).subtype_mk _ }
      eSing.trans (clopenInftyOnePointHomeomorph (hU.preimage (Continuous.prodMk_right s.1)) s.2)
    have hinfS_sub : Infinite ↥S := hS_inf.to_subtype
    obtain ⟨eSNat⟩ := nonempty_equiv_nat_of_countable_infinite ↥S
    have eUlim : ↥Ulim ≃ₜ ℕ × OnePoint ℕ :=
      (Homeomorph.setCongr hslice_cov.symm).trans
        ((homeomorphProdOfDisjointOpen hslice_open hslice_dj eSlice).trans
          (Homeomorph.prodCongr eSNat.symm.toHomeomorphOfDiscrete (.refl (OnePoint ℕ))))
    have hdisc_iso : DiscreteTopology ↥Uiso := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨⟨n, p⟩, hUmem, hnSc, _⟩
      have hp_ne : p ≠ ∞ := fun hp ↦ hnSc (hp ▸ hUmem)
      have heq : ({(⟨(n, p), hUmem, hnSc, trivial⟩ : ↥Uiso)} : Set ↥Uiso) =
          (Subtype.val : ↥Uiso → ℕ × OnePoint ℕ) ⁻¹' {(n, p)} := by ext z; simp [Subtype.ext_iff]
      exact heq ▸ ((isOpen_singleton_nat_prod_onePoint_iff n p).mpr hp_ne).preimage
        continuous_subtype_val
    have hcnt_op : Countable (OnePoint ℕ) :=
      Injective.countable (f := fun p : OnePoint ℕ ↦ p.elim none Option.some) fun p₁ p₂ h ↦ by
        induction p₁ using OnePoint.rec <;> induction p₂ using OnePoint.rec <;> simp_all
    have hinf_sum : Infinite (↥Uiso ⊕ ℕ) := Infinite.of_injective Sum.inr Sum.inr_injective
    obtain ⟨eIsoNat⟩ := nonempty_equiv_nat_of_countable_infinite (↥Uiso ⊕ ℕ)
    have eNatAbsorb : ℕ ⊕ (ℕ × OnePoint ℕ) ≃ₜ ℕ × OnePoint ℕ :=
      (Homeomorph.sumCongr (Homeomorph.prodPUnit.{0, 0} ℕ).symm (.refl (ℕ × OnePoint ℕ))).trans
        ((Homeomorph.prodSumDistrib :
            ℕ × (Unit ⊕ OnePoint ℕ) ≃ₜ (ℕ × Unit) ⊕ (ℕ × OnePoint ℕ)).symm.trans
          (Homeomorph.prodCongr (.refl ℕ) onePointSumUnitHomeomorph))
    exact ⟨eSplit.trans ((Homeomorph.sumCongr (.refl ↥Uiso) (eUlim.trans eNatAbsorb.symm)).trans
      ((Homeomorph.sumAssoc ↥Uiso ℕ (ℕ × OnePoint ℕ)).symm.trans
        ((Homeomorph.sumCongr eIsoNat.symm.toHomeomorphOfDiscrete
          (.refl (ℕ × OnePoint ℕ))).trans eNatAbsorb)))⟩

private theorem isTopologicalBasis_isClopen_onePoint_nat :
    IsTopologicalBasis {V : Set (OnePoint ℕ) | IsClopen V} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.isOpen) fun p U hpU hU ↦ ?_
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨U, ⟨(OnePoint.isClosed_iff_of_mem hpU).mpr (isClosed_discrete _), hU⟩, hpU, Subset.rfl⟩
  | coe k =>
    exact ⟨{(k : OnePoint ℕ)}, ⟨isClosed_singleton, isOpen_singleton_coe_onePoint k⟩, rfl,
      singleton_subset_iff.mpr hpU⟩

private lemma exists_disjoint_infinite_nat {T : Set ℕ} (hT : T.Infinite) :
    ∃ T₁ T₂ : Set ℕ, T₁ ⊆ T ∧ T₂ ⊆ T ∧ Disjoint T₁ T₂ ∧ T₁.Infinite ∧ T₂.Infinite := by
  have hinf : Infinite ↥T := hT.to_subtype
  obtain ⟨φ⟩ := nonempty_equiv_nat_of_countable_infinite ↥T
  refine ⟨Set.range fun k ↦ (φ (2 * k)).1, Set.range fun k ↦ (φ (2 * k + 1)).1,
    by rintro _ ⟨k, rfl⟩; exact (φ (2 * k)).2,
    by rintro _ ⟨k, rfl⟩; exact (φ (2 * k + 1)).2, ?_,
    Set.infinite_range_of_injective fun _ _ h ↦ by have := φ.injective (Subtype.ext h); omega,
    Set.infinite_range_of_injective fun _ _ h ↦ by have := φ.injective (Subtype.ext h); omega⟩
  rw [Set.disjoint_left]
  rintro _ ⟨k₁, rfl⟩ ⟨k₂, h⟩
  have := φ.injective (Subtype.ext h.symm); omega

/-- The product space `ℕ × OnePoint ℕ` is `ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0_nat_prod_onePoint :
    IsKappaHomeoclastic ℵ₀ (ℕ × OnePoint ℕ) := by
  let supp : Set (ℕ × OnePoint ℕ) → Set ℕ := fun W ↦ {n : ℕ | (n, (∞ : OnePoint ℕ)) ∈ W}
  have hmoiety_iff : ∀ {W : Set (ℕ × OnePoint ℕ)}, IsClopen W →
      (IsTopologicalMoiety W ↔ (supp W).Infinite ∧ (supp W)ᶜ.Infinite) := fun {W} hW ↦ by
    rw [isTopologicalMoiety_iff, nonempty_homeomorph_nat_prod_onePoint_iff hW,
      nonempty_homeomorph_nat_prod_onePoint_iff hW.compl]
    exact and_iff_right hW
  have hclast : IsHomeoclastic (ℕ × OnePoint ℕ) := by
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · apply le_antisymm
        (le_generateFrom fun W hW ↦ (show IsTopologicalMoiety W from hW).isClopen.isOpen)
      intro O hO
      rw [@isOpen_iff_forall_mem_open _
        (generateFrom {W : Set (ℕ × OnePoint ℕ) | IsTopologicalMoiety W})]
      rintro ⟨n, p⟩ hnp
      obtain ⟨V₁, V₂, _, hV₂open, hnV₁, hpV₂, hVsub⟩ := isOpen_prod_iff.mp hO n p hnp
      obtain ⟨V, hVcl, hpV, hVV₂⟩ :=
        isTopologicalBasis_isClopen_onePoint_nat.exists_subset_of_mem_open hpV₂ hV₂open
      have hrect_sub : ({n} : Set ℕ) ×ˢ V ⊆ O := by
        rintro ⟨m, q⟩ ⟨hm, hq⟩; rw [mem_singleton_iff] at hm; subst hm; exact hVsub ⟨hnV₁, hVV₂ hq⟩
      have hcompl_inf : ({n}ᶜ : Set ℕ).Infinite := (Set.finite_singleton n).infinite_compl
      obtain ⟨E₁, E₂, hE₁n, hE₂n, hdjE, hE₁_inf, hE₂_inf⟩ := exists_disjoint_infinite_nat hcompl_inf
      have hrectM : ∀ (C D : Set ℕ), n ∉ D → Disjoint C D → C.Infinite → D.Infinite →
          IsTopologicalMoiety (({n} ×ˢ V) ∪ (C ×ˢ Set.univ)) := fun C D hnD hCD hC hD ↦ by
        have hclW : IsClopen (({n} ×ˢ V) ∪ (C ×ˢ Set.univ)) :=
          ((isClopen_discrete {n}).prod hVcl).union ((isClopen_discrete C).prod isClopen_univ)
        rw [hmoiety_iff hclW]
        refine ⟨hC.mono fun m hmC ↦ Or.inr ⟨hmC, trivial⟩,
          hD.mono fun m hmD hmem ↦ hmem.elim
            (fun ⟨hmn, _⟩ ↦ hnD (mem_singleton_iff.mp hmn ▸ hmD))
            (fun ⟨hmC, _⟩ ↦ hCD.le_bot ⟨hmC, hmD⟩)⟩
      have hW₁M := hrectM E₁ E₂ (fun h ↦ hE₂n h (mem_singleton n)) hdjE hE₁_inf hE₂_inf
      have hW₂M := hrectM E₂ E₁ (fun h ↦ hE₁n h (mem_singleton n)) hdjE.symm hE₂_inf hE₁_inf
      have hinter : (({n} ×ˢ V) ∪ (E₁ ×ˢ Set.univ)) ∩ (({n} ×ˢ V) ∪ (E₂ ×ˢ Set.univ)) =
          ({n} : Set ℕ) ×ˢ V := by
        ext ⟨m, q⟩
        simp only [mem_inter_iff, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true]
        refine ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim id fun hm₁ ↦ h₂.elim
            (fun ⟨rfl, _⟩ ↦ False.elim (hE₁n hm₁ (mem_singleton m)))
            (fun hm₂ ↦ False.elim (hdjE.le_bot ⟨hm₁, hm₂⟩)),
          fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
      refine ⟨({n} : Set ℕ) ×ˢ V, hrect_sub, hinter ▸ ?_, ⟨rfl, hpV⟩⟩
      exact @IsOpen.inter _ (generateFrom {W : Set (ℕ × OnePoint ℕ) | IsTopologicalMoiety W}) _ _
        (GenerateOpen.basic _ hW₁M) (GenerateOpen.basic _ hW₂M)
    · intro A B hA hB _ hunion
      rw [nonempty_homeomorph_nat_prod_onePoint_iff hA,
        nonempty_homeomorph_nat_prod_onePoint_iff hB]
      by_contra hneither
      push Not at hneither
      have hcov_supp : supp A ∪ supp B = Set.univ := Set.eq_univ_of_forall fun n ↦ by
        have hmem : (n, (∞ : OnePoint ℕ)) ∈ A ∪ B := hunion ▸ mem_univ (n, ∞)
        exact hmem
      exact Set.infinite_univ (hcov_supp ▸ hneither.1.union hneither.2)
    · intro U hU
      rw [nonempty_homeomorph_nat_prod_onePoint_iff hU]
      refine ⟨fun hS_inf ↦ ?_, fun ⟨M, hMU, hM⟩ ↦
        ((hmoiety_iff hM.isClopen).mp hM).1.mono fun n hn ↦ hMU hn⟩
      obtain ⟨S₁, S₂, hS₁U, _, hdjS, hS₁_inf, hS₂_inf⟩ := exists_disjoint_infinite_nat hS_inf
      let M : Set (ℕ × OnePoint ℕ) := U ∩ (S₁ ×ˢ Set.univ)
      have hMcl : IsClopen M := hU.inter ((isClopen_discrete S₁).prod isClopen_univ)
      refine ⟨M, inter_subset_left, (hmoiety_iff hMcl).mpr
        ⟨hS₁_inf.mono fun n hn ↦ ⟨hS₁U hn, hn, trivial⟩,
          hS₂_inf.mono fun n hn₂ ⟨_, hn₁, _⟩ ↦ hdjS.le_bot ⟨hn₁, hn₂⟩⟩⟩
  let P : ℕ → Set ℕ := fun k ↦ Set.range fun j : ℕ ↦ Nat.pairEquiv (k, j)
  have hP_dj : Pairwise (Disjoint on P) := fun _ _ hk ↦ Set.disjoint_left.mpr <| by
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact hk (congrArg Prod.fst (Nat.pairEquiv.injective h.symm))
  have hP_cov : (⋃ k : ℕ, P k) = Set.univ := Set.eq_univ_of_forall fun n ↦
    mem_iUnion.mpr ⟨(Nat.pairEquiv.symm n).1, (Nat.pairEquiv.symm n).2,
      Nat.pairEquiv.apply_symm_apply n⟩
  have hP_inf : ∀ k : ℕ, (P k).Infinite := fun k ↦
    Set.infinite_range_of_injective fun _ _ h ↦ congrArg Prod.snd (Nat.pairEquiv.injective h)
  let φ : (ℵ₀ : Cardinal.{0}).out ≃ ℕ := equivAleph0Out
  refine isKappaHomeoclastic_iff_indexed.mpr
    ⟨le_rfl, hclast, fun i ↦ (P (φ i)) ×ˢ Set.univ, ?_, ?_, fun i ↦ ?_⟩
  · intro _ _ hi
    exact Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨hn₁, _⟩ ⟨hn₂, _⟩ ↦
      (hP_dj (φ.injective.ne hi)).le_bot ⟨hn₁, hn₂⟩
  · ext ⟨n, _⟩
    simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
    obtain ⟨k, hnk⟩ := mem_iUnion.mp (hP_cov ▸ mem_univ n)
    exact ⟨φ.symm k, by simpa using hnk⟩
  · have hcl : IsClopen ((P (φ i)) ×ˢ (Set.univ : Set (OnePoint ℕ))) :=
      (isClopen_discrete (P (φ i))).prod isClopen_univ
    rw [hmoiety_iff hcl]
    have hsupp_eq : supp ((P (φ i)) ×ˢ Set.univ) = P (φ i) := by ext n; simp [supp]
    rw [hsupp_eq]
    have hne_succ : φ i + 1 ≠ φ i := Nat.succ_ne_self (φ i)
    exact ⟨hP_inf (φ i), (hP_inf (φ i + 1)).mono (hP_dj hne_succ).subset_compl_right⟩

/-- The product space `ℕ × OnePoint ℕ` is homeoclastic. -/
theorem isHomeoclastic_nat_prod_onePoint : IsHomeoclastic (ℕ × OnePoint ℕ) :=
  isKappaHomeoclastic_aleph0_nat_prod_onePoint.isHomeoclastic

attribute [instance] TopologicalSpace.isHomeoclastic_nat_prod_onePoint

end NatProdOnePoint

end TopologicalSpace

namespace Ordinal
/-- The ordinal space $\omega^2$ (`Set.Iio (Ordinal.omega0 ^ 2)`) equipped with the order topology
is `ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0_iio_omega0_sq :
    TopologicalSpace.IsKappaHomeoclastic ℵ₀ (Set.Iio (Ordinal.omega0.{u} ^ 2)) :=
  (Homeomorph.isKappaHomeoclastic_aleph0_iff iioOmega0SqHomeomorphNatProdOnePoint).mpr
    TopologicalSpace.isKappaHomeoclastic_aleph0_nat_prod_onePoint

/-- The ordinal space $\omega^2$ (`Set.Iio (Ordinal.omega0 ^ 2)`) equipped with the order topology
is homeoclastic. -/
theorem isHomeoclastic_iio_omega0_sq :
    TopologicalSpace.IsHomeoclastic (Set.Iio (Ordinal.omega0.{u} ^ 2)) :=
  isKappaHomeoclastic_aleph0_iio_omega0_sq.isHomeoclastic

attribute [instance] Ordinal.isHomeoclastic_iio_omega0_sq

end Ordinal

/-! ### 6. The Sorgenfrey line $\mathbb{S}$ -/

namespace TopologicalSpace.SorgenfreyLine
open _root_.TopologicalSpace (SorgenfreyLine)
open _root_.TopologicalSpace.SorgenfreyLine

private noncomputable def orderIsoToHomeomorph (e : SorgenfreyLine ≃o SorgenfreyLine) :
    SorgenfreyLine ≃ₜ SorgenfreyLine where
  toEquiv := e.toEquiv
  continuous_toFun := by
    rw [isTopologicalBasis_sorgenfreyBasis.eq_generateFrom, continuous_generateFrom_iff]
    intro U hU
    obtain ⟨a, b, _, rfl⟩ := mem_sorgenfreyBasis_iff.mp hU
    have hpre : e ⁻¹' Set.Ico a b = Set.Ico (e.symm a) (e.symm b) := by
      ext x; simp [OrderIso.lt_symm_apply]
    exact hpre ▸ isOpen_Ico _ _
  continuous_invFun := by
    rw [isTopologicalBasis_sorgenfreyBasis.eq_generateFrom, continuous_generateFrom_iff]
    intro U hU
    obtain ⟨a, b, _, rfl⟩ := mem_sorgenfreyBasis_iff.mp hU
    have hpre : e.symm ⁻¹' Set.Ico a b = Set.Ico (e a) (e b) := by ext x; simp
    exact hpre ▸ isOpen_Ico _ _

private noncomputable def icoZeroOneHomeomorphIco {a b : SorgenfreyLine} (hab : a < b) :
    Set.Ico (0 : SorgenfreyLine) (ofReal 1) ≃ₜ Set.Ico a b := by
  let m : ℝ := b.toReal - a.toReal
  have hm : 0 < m := sub_pos.mpr (toReal_lt_toReal.mpr hab)
  let eOrd : SorgenfreyLine ≃o SorgenfreyLine :=
    { toFun := fun x ↦ ofReal (m * x.toReal + a.toReal)
      invFun := fun y ↦ ofReal ((y.toReal - a.toReal) / m)
      left_inv := fun x ↦ SorgenfreyLine.ext (by simp [mul_div_cancel_left₀ _ hm.ne'])
      right_inv := fun y ↦ SorgenfreyLine.ext (by simp [mul_div_cancel₀ _ hm.ne'])
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, ofReal_le_ofReal, add_le_add_iff_right,
          mul_le_mul_iff_right₀ hm, toReal_le_toReal] }
  let eTop := orderIsoToHomeomorph eOrd
  have himg : eTop '' Set.Ico (0 : SorgenfreyLine) (ofReal 1) = Set.Ico a b := by
    ext y
    simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨x, ⟨hx₀, hx₁⟩, rfl⟩
      have hx₀' : 0 ≤ x.toReal := toReal_le_toReal.mpr hx₀
      have hx₁' : x.toReal < 1 := toReal_lt_toReal.mpr hx₁
      refine ⟨toReal_le_toReal.mp (show a.toReal ≤ m * x.toReal + a.toReal by
        linarith [mul_nonneg hm.le hx₀']),
        toReal_lt_toReal.mp (show m * x.toReal + a.toReal < b.toReal by
          linarith [mul_lt_mul_of_pos_left hx₁' hm])⟩
    · rintro ⟨hay, hyb⟩
      refine ⟨eTop.symm y, ⟨?_, ?_⟩, eTop.apply_symm_apply y⟩
      · exact toReal_le_toReal.mp (show 0 ≤ (y.toReal - a.toReal) / m from
          div_nonneg (sub_nonneg.mpr (toReal_le_toReal.mpr hay)) hm.le)
      · exact toReal_lt_toReal.mp (show (y.toReal - a.toReal) / m < 1 from
          (div_lt_one hm).mpr (sub_lt_sub_right (toReal_lt_toReal.mpr hyb) a.toReal))
  exact (eTop.image _).trans (Homeomorph.setCongr himg)

/-- The Sorgenfrey line is homeomorphic to `ℕ × [0, 1)` (where `[0, 1)` is
`Set.Ico (0 : SorgenfreyLine) (ofReal 1)`). -/
theorem nonempty_homeomorph_nat_prod_Ico_zero_one :
    Nonempty (SorgenfreyLine ≃ₜ ℕ × Set.Ico (0 : SorgenfreyLine) (ofReal 1)) := by
  let A : ℤ → Set SorgenfreyLine := fun z ↦ Set.Ico (ofReal (z : ℝ)) (ofReal ((z : ℝ) + 1))
  have hAdj : Pairwise (Disjoint on A) := pairwise_disjoint_of_lt fun z₁ z₂ hlt ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have hle : (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have h₁ : x.toReal < (z₁ : ℝ) + 1 := by simpa [A] using toReal_lt_toReal.mpr hx₁.2
      have h₂ : (z₂ : ℝ) ≤ x.toReal := by simpa [A] using toReal_le_toReal.mpr hx₂.1
      linarith
  have hAcov : (⋃ z : ℤ, A z) = Set.univ := by
    ext x
    simp only [A, mem_iUnion, mem_Ico, mem_univ, iff_true]
    exact ⟨Int.floor x.toReal, toReal_le_toReal.mp (Int.floor_le x.toReal),
      toReal_lt_toReal.mp (Int.lt_floor_add_one x.toReal)⟩
  let eZ : ∀ z : ℤ, A z ≃ₜ Set.Ico (0 : SorgenfreyLine) (ofReal 1) := fun _ ↦
    (icoZeroOneHomeomorphIco (ofReal_lt_ofReal.mpr (by linarith))).symm
  exact ⟨(Homeomorph.Set.univ SorgenfreyLine).symm.trans
    ((Homeomorph.setCongr hAcov.symm).trans
      ((homeomorphProdOfDisjointOpen (fun _ ↦ isOpen_Ico _ _) hAdj eZ).trans
        (Homeomorph.prodCongr Equiv.intEquivNat.toHomeomorphOfDiscrete (.refl _))))⟩

/-- Every nonempty basic half-open interval `Set.Ico a b` (`a < b`) in `SorgenfreyLine` is
homeomorphic to `SorgenfreyLine`. -/
theorem nonempty_Ico_homeomorph {a b : SorgenfreyLine} (hab : a < b) :
    Nonempty (Set.Ico a b ≃ₜ SorgenfreyLine) := by
  let U₀ : Set SorgenfreyLine := Set.Ico (0 : SorgenfreyLine) (ofReal 1)
  let ep : ℕ → SorgenfreyLine := fun n ↦ ofReal (1 - (1 / 2 : ℝ) ^ n)
  have hep_lt : ∀ n : ℕ, ep n < ep (n + 1) := fun n ↦ by
    rw [ofReal_lt_ofReal, pow_succ]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
  have hep_mono : StrictMono ep := strictMono_nat_of_lt_succ hep_lt
  let C : ℕ → Set SorgenfreyLine := fun n ↦ Set.Ico (ep n) (ep (n + 1))
  have hCdj : Pairwise (Disjoint on C) := pairwise_disjoint_of_lt fun m n hlt ↦
    Set.disjoint_left.mpr fun _ hxm hxn ↦
      (lt_of_lt_of_le hxm.2 ((hep_mono.monotone (Nat.succ_le_of_lt hlt)).trans hxn.1)).false
  have hCcov : (⋃ n : ℕ, C n) = U₀ := by
    classical
    refine Subset.antisymm (iUnion_subset fun n y hy ↦ ?_) fun x ⟨hx₀, hx₁⟩ ↦ ?_
    · have hep0 : ep 0 = 0 := by simp [ep]
      have hy2 : y.toReal < 1 - (1 / 2 : ℝ) ^ (n + 1) :=
        by simpa [ep] using toReal_lt_toReal.mpr hy.2
      exact ⟨(hep0 ▸ hep_mono.monotone (Nat.zero_le n)).trans hy.1,
        toReal_lt_toReal.mp (show y.toReal < 1 by
          linarith [hy2, show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) by positivity])⟩
    · have hpos : 0 < 1 - x.toReal := sub_pos.mpr (toReal_lt_toReal.mpr hx₁)
      have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < 1 - x.toReal :=
        exists_pow_lt_of_lt_one hpos (by norm_num)
      set m₀ := Nat.find hex
      have hspec : (1 / 2 : ℝ) ^ m₀ < 1 - x.toReal := Nat.find_spec hex
      have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
        have hx₀' : 0 ≤ x.toReal := by simpa using toReal_le_toReal.mpr hx₀
        rw [h0, pow_zero] at hspec; linarith
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
      have hge : ¬ (1 / 2 : ℝ) ^ n < 1 - x.toReal := Nat.find_min hex (by omega)
      rw [hn] at hspec
      change (1 / 2 : ℝ) ^ (n + 1) < 1 - x.toReal at hspec
      exact mem_iUnion.mpr ⟨n,
        toReal_le_toReal.mp (show 1 - (1 / 2 : ℝ) ^ n ≤ x.toReal by linarith),
        toReal_lt_toReal.mp (show x.toReal < 1 - (1 / 2 : ℝ) ^ (n + 1) by linarith)⟩
  obtain ⟨eSU₀⟩ := nonempty_homeomorph_nat_prod_Ico_zero_one
  exact ⟨(icoZeroOneHomeomorphIco hab).symm.trans ((Homeomorph.setCongr hCcov.symm).trans
    ((homeomorphProdOfDisjointOpen (fun _ ↦ isOpen_Ico _ _) hCdj
      fun n ↦ (icoZeroOneHomeomorphIco (hep_lt n)).symm).trans eSU₀.symm))⟩

/-- The product `ℕ × SorgenfreyLine` (with discrete `ℕ`) is homeomorphic to `SorgenfreyLine`. -/
theorem nonempty_nat_prod_homeomorph : Nonempty (ℕ × SorgenfreyLine ≃ₜ SorgenfreyLine) := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_nat_prod_Ico_zero_one
  obtain ⟨e₂⟩ := nonempty_Ico_homeomorph (ofReal_lt_ofReal.mpr zero_lt_one)
  exact ⟨(Homeomorph.prodCongr (.refl ℕ) e₂.symm).trans e₁.symm⟩

private lemma exists_clopen_Ico_partition_of_subset_Ico {V : Set SorgenfreyLine} (hV : IsClopen V)
    {a₀ b₀ : SorgenfreyLine} (hsub : V ⊆ Set.Ico a₀ b₀) :
    ∃ 𝒞 : Set (Set SorgenfreyLine), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = V ∧
      ∀ J ∈ 𝒞, ∃ a b : SorgenfreyLine, a < b ∧ J = Set.Ico a b := by
  let L : SorgenfreyLine → Set ℝ := fun x ↦
    {w : ℝ | a₀.toReal ≤ w ∧ w ≤ x.toReal ∧ Set.Icc (ofReal w) x ⊆ V}
  let R : SorgenfreyLine → Set ℝ := fun x ↦
    {y : ℝ | x.toReal < y ∧ y ≤ b₀.toReal ∧ Set.Ico x (ofReal y) ⊆ V}
  let l : SorgenfreyLine → ℝ := fun x ↦ sInf (L x)
  let r : SorgenfreyLine → ℝ := fun x ↦ sSup (R x)
  let I : SorgenfreyLine → Set SorgenfreyLine := fun x ↦ Set.Ico (ofReal (l x)) (ofReal (r x))
  have hxL : ∀ {x : SorgenfreyLine}, x ∈ V → x.toReal ∈ L x := fun {x} hx ↦
    ⟨toReal_le_toReal.mpr (hsub hx).1, le_rfl, fun u hu ↦
      le_antisymm hu.2 (by simpa using hu.1) ▸ hx⟩
  have hL_bdd : ∀ x : SorgenfreyLine, BddBelow (L x) := fun _ ↦ ⟨a₀.toReal, fun _ hw ↦ hw.1⟩
  have hR_ne : ∀ {x : SorgenfreyLine}, x ∈ V → (R x).Nonempty := fun {x} hx ↦ by
    obtain ⟨c, hxc, hcV⟩ := isOpen_iff_forall_exists_Ico.mp hV.isOpen x hx
    refine ⟨min c.toReal b₀.toReal,
      lt_min (toReal_lt_toReal.mpr hxc) (toReal_lt_toReal.mpr (hsub hx).2),
      min_le_right _ _, fun u hu ↦ hcV ⟨hu.1, ?_⟩⟩
    exact lt_of_lt_of_le hu.2 (toReal_le_toReal.mp (min_le_left c.toReal b₀.toReal))
  have hR_bdd : ∀ x : SorgenfreyLine, BddAbove (R x) := fun _ ↦ ⟨b₀.toReal, fun _ hy ↦ hy.2.1⟩
  have hl_mem : ∀ {x : SorgenfreyLine}, x ∈ V → l x ∈ L x := fun {x} hx ↦ by
    have ha₀l : a₀.toReal ≤ l x := le_csInf ⟨x.toReal, hxL hx⟩ fun _ hw ↦ hw.1
    have hlx : l x ≤ x.toReal := csInf_le (hL_bdd x) (hxL hx)
    have hIoc : Set.Ioc (ofReal (l x)) x ⊆ V := fun u hu ↦ by
      obtain ⟨w, hwL, hwu⟩ :=
        exists_lt_of_csInf_lt ⟨x.toReal, hxL hx⟩ (toReal_lt_toReal.mpr hu.1)
      exact hwL.2.2 ⟨(ofReal_lt_ofReal.mpr hwu).le, hu.2⟩
    have hleft : ofReal (l x) ∈ V := by
      rcases eq_or_lt_of_le hlx with heq | hlt
      · simpa [heq] using hx
      · have hlt' : ofReal (l x) < x := by simpa using ofReal_lt_ofReal.mpr hlt
        exact hV.isClosed.closure_subset
          (closure_mono (Set.Ioo_subset_Ioc_self.trans hIoc) (left_mem_closure_Ioo hlt'))
    exact ⟨ha₀l, hlx, fun u hu ↦ (eq_or_lt_of_le hu.1).elim (fun h ↦ h ▸ hleft)
      fun hlt ↦ hIoc ⟨hlt, hu.2⟩⟩
  have hxr : ∀ {x : SorgenfreyLine}, x ∈ V → x.toReal < r x := fun {x} hx ↦
    let ⟨y, hyR⟩ := hR_ne hx; lt_of_lt_of_le hyR.1 (le_csSup (hR_bdd x) hyR)
  have hIco_r : ∀ {x : SorgenfreyLine}, x ∈ V → Set.Ico x (ofReal (r x)) ⊆ V := fun {x} hx u hu ↦ by
    obtain ⟨y, hyR, huy⟩ := exists_lt_of_lt_csSup (hR_ne hx) (toReal_lt_toReal.mpr hu.2)
    exact hyR.2.2 ⟨hu.1, toReal_lt_toReal.mp huy⟩
  have hI_sub : ∀ {x : SorgenfreyLine}, x ∈ V → I x ⊆ V := fun {x} hx u hu ↦
    (le_or_gt u x).elim (fun hux ↦ (hl_mem hx).2.2 ⟨hu.1, hux⟩) fun hxu ↦ hIco_r hx ⟨hxu.le, hu.2⟩
  have hr_notMem : ∀ {x : SorgenfreyLine}, x ∈ V → ofReal (r x) ∉ V := fun {x} hx hrV ↦ by
    obtain ⟨d, hrd, hdV⟩ := isOpen_iff_forall_exists_Ico.mp hV.isOpen (ofReal (r x)) hrV
    let y₁ : ℝ := min d.toReal b₀.toReal
    have hry₁ : r x < y₁ := lt_min (toReal_lt_toReal.mpr hrd) (toReal_lt_toReal.mpr (hsub hrV).2)
    have hy₁R : y₁ ∈ R x := ⟨(hxr hx).trans hry₁, min_le_right _ _, fun u hu ↦
      (lt_or_ge u (ofReal (r x))).elim (fun hur ↦ hIco_r hx ⟨hu.1, hur⟩) fun hru ↦
        hdV ⟨hru, lt_of_lt_of_le hu.2 (toReal_le_toReal.mp (min_le_left _ _))⟩⟩
    exact (not_le_of_gt hry₁) (le_csSup (hR_bdd x) hy₁R)
  refine ⟨I '' V, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hxV, rfl⟩ _ ⟨y, hyV, rfl⟩ hne
    refine Set.disjoint_left.mpr fun u hux huy ↦ hne ?_
    have hreq : r x = r y := by
      rcases lt_trichotomy (r x) (r y) with hlt | heq | hgt
      · exact False.elim
          (hr_notMem hxV (hI_sub hyV ⟨huy.1.trans hux.2.le, ofReal_lt_ofReal.mpr hlt⟩))
      · exact heq
      · exact False.elim
          (hr_notMem hyV (hI_sub hxV ⟨hux.1.trans huy.2.le, ofReal_lt_ofReal.mpr hgt⟩))
    have hleq : l x = l y := by
      rcases lt_trichotomy (l x) (l y) with hlt | heq | hgt
      · exfalso
        have hlxLy : l x ∈ L y := ⟨(hl_mem hxV).1, hlt.le.trans (hl_mem hyV).2.1, fun v hv ↦
          hI_sub hxV ⟨hv.1, lt_of_le_of_lt hv.2 (by
            rw [← toReal_lt_toReal, toReal_ofReal, hreq]; exact hxr hyV)⟩⟩
        exact (not_le_of_gt hlt) (csInf_le (hL_bdd y) hlxLy)
      · exact heq
      · exfalso
        have hlyLx : l y ∈ L x := ⟨(hl_mem hyV).1, hgt.le.trans (hl_mem hxV).2.1, fun v hv ↦
          hI_sub hyV ⟨hv.1, lt_of_le_of_lt hv.2 (by
            rw [← toReal_lt_toReal, toReal_ofReal, ← hreq]; exact hxr hxV)⟩⟩
        exact (not_le_of_gt hgt) (csInf_le (hL_bdd x) hlyLx)
    simp only [I, hleq, hreq]
  · refine Subset.antisymm (by rintro u ⟨_, ⟨x, hxV, rfl⟩, hu⟩; exact hI_sub hxV hu)
      fun x hx ↦ ⟨I x, ⟨x, hx, rfl⟩,
        ⟨toReal_le_toReal.mp (hl_mem hx).2.1, toReal_lt_toReal.mp (hxr hx)⟩⟩
  · rintro _ ⟨x, hxV, rfl⟩
    exact ⟨ofReal (l x), ofReal (r x),
      ofReal_lt_ofReal.mpr (lt_of_le_of_lt (hl_mem hxV).2.1 (hxr hxV)), rfl⟩

/-- Every nonempty clopen subspace of `SorgenfreyLine` is homeomorphic to `SorgenfreyLine`. -/
theorem nonempty_homeomorph_of_isClopen {U : Set SorgenfreyLine} (hU : IsClopen U)
    (hne : U.Nonempty) :
    Nonempty (U ≃ₜ SorgenfreyLine) := by
  let Az : ℤ → Set SorgenfreyLine := fun z ↦ Set.Ico (ofReal (z : ℝ)) (ofReal ((z : ℝ) + 1))
  have hVz : ∀ z : ℤ,
      ∃ 𝒞 : Set (Set SorgenfreyLine), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = U ∩ Az z ∧
        ∀ J ∈ 𝒞, ∃ a b : SorgenfreyLine, a < b ∧ J = Set.Ico a b := fun z ↦
    exists_clopen_Ico_partition_of_subset_Ico (hU.inter (isClopen_Ico _ _)) inter_subset_right
  choose 𝒞 h𝒞_dj h𝒞_cov h𝒞_Ico using hVz
  let 𝒟 : Set (Set SorgenfreyLine) := ⋃ z : ℤ, 𝒞 z
  have h𝒟_Ico : ∀ J ∈ 𝒟, ∃ a b : SorgenfreyLine, a < b ∧ J = Set.Ico a b := fun J hJ ↦
    let ⟨z, hJz⟩ := mem_iUnion.mp hJ; h𝒞_Ico z J hJz
  have h𝒟_dj : 𝒟.PairwiseDisjoint id := fun J₁ hJ₁ J₂ hJ₂ hne ↦ by
    obtain ⟨z₁, hJ₁z⟩ := mem_iUnion.mp hJ₁
    obtain ⟨z₂, hJ₂z⟩ := mem_iUnion.mp hJ₂
    by_cases hz : z₁ = z₂
    · subst hz; exact h𝒞_dj z₁ hJ₁z hJ₂z hne
    · have hsub₁ : J₁ ⊆ Az z₁ :=
        (subset_sUnion_of_mem hJ₁z).trans ((h𝒞_cov z₁).subset.trans inter_subset_right)
      have hsub₂ : J₂ ⊆ Az z₂ :=
        (subset_sUnion_of_mem hJ₂z).trans ((h𝒞_cov z₂).subset.trans inter_subset_right)
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have ha₁ := hsub₁ hx₁
      have ha₂ := hsub₂ hx₂
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hle : (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        have h₁ : x.toReal < (z₁ : ℝ) + 1 := by simpa [Az] using toReal_lt_toReal.mpr ha₁.2
        have h₂ : (z₂ : ℝ) ≤ x.toReal := by simpa [Az] using toReal_le_toReal.mpr ha₂.1
        linarith
      · have hle : (z₂ : ℝ) + 1 ≤ (z₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        have h₁ : x.toReal < (z₂ : ℝ) + 1 := by simpa [Az] using toReal_lt_toReal.mpr ha₂.2
        have h₂ : (z₁ : ℝ) ≤ x.toReal := by simpa [Az] using toReal_le_toReal.mpr ha₁.1
        linarith
  have h𝒟_cov : (⋃ J : ↥𝒟, J.1) = U := by
    ext x
    simp only [mem_iUnion, Subtype.exists]
    refine ⟨fun ⟨J, hJ𝒟, hxJ⟩ ↦ ?_, fun hxU ↦ ?_⟩
    · obtain ⟨z, hJz⟩ := mem_iUnion.mp hJ𝒟
      exact ((h𝒞_cov z).subset ⟨J, hJz, hxJ⟩).1
    · let z : ℤ := Int.floor x.toReal
      obtain ⟨J, hJz, hxJ⟩ := (h𝒞_cov z).symm.subset ⟨hxU,
        toReal_le_toReal.mp (Int.floor_le x.toReal),
        toReal_lt_toReal.mp (Int.lt_floor_add_one x.toReal)⟩
      exact ⟨J, mem_iUnion.mpr ⟨z, hJz⟩, hxJ⟩
  have h𝒟_count : Countable ↥𝒟 := by
    have hrat : ∀ J : ↥𝒟, ∃ q : ℚ, ofReal (q : ℝ) ∈ J.1 := fun J ↦ by
      obtain ⟨a, b, hab, hJeq⟩ := h𝒟_Ico J.1 J.2
      obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (toReal_lt_toReal.mpr hab)
      exact ⟨q, hJeq ▸ ⟨toReal_le_toReal.mp haq.le, toReal_lt_toReal.mp hqb⟩⟩
    choose q hq using hrat
    exact Injective.countable (f := q) fun J₁ J₂ heq ↦ by
      by_contra hne
      exact (h𝒟_dj J₁.2 J₂.2 (Subtype.coe_ne_coe.mpr hne)).le_bot ⟨hq J₁, heq ▸ hq J₂⟩
  obtain ⟨x₀, hx₀U⟩ := hne
  obtain ⟨J₀, _⟩ := mem_iUnion.mp (h𝒟_cov.symm ▸ hx₀U)
  have hJ_open : ∀ J : ↥𝒟, IsOpen J.1 := fun J ↦ by
    obtain ⟨a, b, _, hJeq⟩ := h𝒟_Ico J.1 J.2
    exact hJeq ▸ isOpen_Ico a b
  let eJ : ∀ J : ↥𝒟, J.1 ≃ₜ SorgenfreyLine := fun J ↦
    let hspec := (h𝒟_Ico J.1 J.2).choose_spec.choose_spec
    (Homeomorph.setCongr hspec.2).trans (Classical.choice (nonempty_Ico_homeomorph hspec.1))
  let τ𝒟 : TopologicalSpace ↥𝒟 := ⊥
  have hdisc𝒟 : @DiscreteTopology ↥𝒟 τ𝒟 := ⟨rfl⟩
  have hinf_prod : Infinite (↥𝒟 × ℕ) :=
    Infinite.of_injective (fun n : ℕ ↦ (J₀, n)) fun _ _ h ↦ congrArg Prod.snd h
  obtain ⟨e𝒟Nat⟩ := nonempty_equiv_nat_of_countable_infinite (↥𝒟 × ℕ)
  obtain ⟨eNatS⟩ := nonempty_nat_prod_homeomorph
  have eU𝒟 : U ≃ₜ ↥𝒟 × SorgenfreyLine :=
    (Homeomorph.setCongr h𝒟_cov.symm).trans
      (@homeomorphProdOfDisjointOpen ↥𝒟 SorgenfreyLine SorgenfreyLine τ𝒟 hdisc𝒟 _ _
        (fun J ↦ J.1) hJ_open (fun J₁ J₂ hne ↦ h𝒟_dj J₁.2 J₂.2 (Subtype.coe_ne_coe.mpr hne)) eJ)
  exact ⟨eU𝒟.trans ((Homeomorph.prodCongr (.refl ↥𝒟) eNatS.symm).trans
    ((Homeomorph.prodAssoc ↥𝒟 ℕ SorgenfreyLine).symm.trans
      ((Homeomorph.prodCongr e𝒟Nat.symm.toHomeomorphOfDiscrete (.refl SorgenfreyLine)).trans
        eNatS)))⟩

/-- A subset of `SorgenfreyLine` is a topological moiety if and only if it is clopen, nonempty, and
not equal to `Set.univ`. -/
theorem isTopologicalMoiety_iff {M : Set SorgenfreyLine} :
    IsTopologicalMoiety M ↔ IsClopen M ∧ M.Nonempty ∧ M ≠ Set.univ :=
  isTopologicalMoiety_iff_isClopen_nonempty_ne_univ
    fun _ hU hne ↦ nonempty_homeomorph_of_isClopen hU hne

/-- The Sorgenfrey line is homeoclastic. -/
theorem isHomeoclastic : IsHomeoclastic SorgenfreyLine :=
  isHomeoclastic_of_clopen_homeomorph isTopologicalBasis_isClopen
    fun _ hU hne ↦ nonempty_homeomorph_of_isClopen hU hne

attribute [instance] TopologicalSpace.SorgenfreyLine.isHomeoclastic

/-- The Sorgenfrey line is `ℵ₀`-homeoclastic. -/
theorem isKappaHomeoclastic_aleph0 : IsKappaHomeoclastic ℵ₀ SorgenfreyLine :=
  isKappaHomeoclastic_aleph0_of_nat_prod_homeomorph isTopologicalBasis_isClopen
    (fun _ hU hne ↦ nonempty_homeomorph_of_isClopen hU hne) nonempty_nat_prod_homeomorph
end TopologicalSpace.SorgenfreyLine
end Papers.arxiv_2608_28211
