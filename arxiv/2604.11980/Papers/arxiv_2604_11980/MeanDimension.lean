module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Cordeiro, Maria José Pacifico,
   Xuan Zhang, "Mean dimension of general iterated function systems", arXiv:2604.11980,
   https://arxiv.org/abs/2604.11980. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.11980/README.md.
-/

public import PaperLib.Dynamics.Amenable.GromovMeanDimension
public import PaperLib.Topology.Dimension.EuclideanDimension
public import Papers.arxiv_2604_11980.Defs

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Topological Mean Dimension of Generalized Iterated Function Systems

This module formalizes the topological mean dimension theory for generalized iterated function
systems developed in the second half of Section 2 (`MeanIFS_Submeter.tex`, lines 195–292) of
`arXiv:2604.11980`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.11980».IsOpenCoverOn`, `Papers.«arxiv-2604.11980».RefinesOn`,
  `Papers.«arxiv-2604.11980».coverJoin`, `Papers.«arxiv-2604.11980».coverOrd`,
  `Papers.«arxiv-2604.11980».coverDeg`, `Papers.«arxiv-2604.11980».coverDeg_le_of_hasCoveringDimLE`.
- `Papers.«arxiv-2604.11980».IsMapCoverCompatible`,
  `Papers.«arxiv-2604.11980».IsSystemCoverCompatible`, `Papers.«arxiv-2604.11980».compatibleMaps`,
  `Papers.«arxiv-2604.11980».isMapCoverCompatible_of_fiber_subset`,
  `Papers.«arxiv-2604.11980».coverDeg_le_of_isMapCoverCompatible`,
  `Papers.«arxiv-2604.11980».coverDeg_coverJoin_le`,
  `Papers.«arxiv-2604.11980».exists_coverDeg_coverJoin_gt_max`.
- `Papers.«arxiv-2604.11980».pullbackCover`, `Papers.«arxiv-2604.11980».iteratedCover`,
  `Papers.«arxiv-2604.11980».coverDeg_iteratedCover_add_le`,
  `Papers.«arxiv-2604.11980».tendsto_coverDeg_iteratedCover_div`,
  `Papers.«arxiv-2604.11980».pathMeanDim`, `Papers.«arxiv-2604.11980».meanDim`,
  `Papers.«arxiv-2604.11980».meanDim_eq_zero_of_hasFiniteCoveringDim`,
  `Papers.«arxiv-2604.11980».pathMeanDim_eq_iSup_seq`.
- `Papers.«arxiv-2604.11980».pathMeanDim_constPath_iter`,
  `Papers.«arxiv-2604.11980».meanDim_eq_top_of_iter_mem`,
  `Papers.«arxiv-2604.11980».pathMeanDim_singleton_eq_meanDim`,
  `Papers.«arxiv-2604.11980».meanDim_shiftPowers_eq_top`,
  `Papers.«arxiv-2604.11980».pathMeanDim_torusUnionShift_examples`.

## Source correspondence

Corresponds to `MeanIFS_Submeter.tex`, lines 195–292: finite open covers, refinement, order
$\mathrm{ord}(\alpha, A)$, covering degree $\mathcal{D}(\alpha)$, and join $\alpha \vee \beta$
(lines 195–200); $\alpha$-compatibility and $\mathfrak{V}(\alpha)$ (lines 201–204); Lemma 2.3
(`\label{lem:comp}`, lines 205–209) and Lindenstrauss–Weiss Proposition 2.4; iterated pullback
covers $v^{-\sigma(n)}\alpha$ and $\alpha_a^b(\sigma)$ (lines 212–215); pathwise and system mean
dimensions $\mathrm{mdim}(X, \mathfrak{V}, \sigma)$ and $\mathrm{mdim}(X, \mathfrak{V})$
(lines 217–222); finite-dimensional vanishing (lines 224–225); Lemma 2.5 (lines 229–245);
Proposition 2.6 (`\label{p1}`, lines 251–274); Corollary 2.7 (`\label{c1}`, lines 276–283); and
Example 2.8(1)–(2) (lines 285–292).
-/

@[expose] public section

namespace Papers.arxiv_2604_11980

open Set Filter Topology
open scoped ENNReal

/-! ## Section 1: Finite Open Covers, Order, Covering Degree, and Join -/

section CoverCombinatorics
variable {X : Type*}

/-- A collection `β` refines `α` on `A` (`β ≻ α` on `A`) when every `U ∈ β` satisfies
`U ∩ A ⊆ V ∩ A` for some `V ∈ α`. -/
def RefinesOn (A : Set X) (β α : Finset (Set X)) : Prop :=
  ∀ U ∈ β, ∃ V ∈ α, U ∩ A ⊆ V ∩ A

/-- Definitional unfolding of `RefinesOn`. -/
theorem refinesOn_def (A : Set X) (β α : Finset (Set X)) :
    RefinesOn A β α = ∀ U ∈ β, ∃ V ∈ α, U ∩ A ⊆ V ∩ A := rfl

/-- Unfolding equivalence for `RefinesOn`. -/
@[simp, grind =] theorem refinesOn_iff {A : Set X} {β α : Finset (Set X)} :
    RefinesOn A β α ↔ ∀ U ∈ β, ∃ V ∈ α, U ∩ A ⊆ V ∩ A := Iff.rfl

/-- Reflexivity of `RefinesOn`. -/
theorem RefinesOn.refl (A : Set X) (α : Finset (Set X)) : RefinesOn A α α :=
  fun U hU ↦ ⟨U, hU, Subset.rfl⟩

/-- Transitivity of `RefinesOn`. -/
theorem RefinesOn.trans {A : Set X} {γ β α : Finset (Set X)} (h₁ : RefinesOn A γ β)
    (h₂ : RefinesOn A β α) : RefinesOn A γ α := fun U hU ↦ by
  obtain ⟨V, hV, hUV⟩ := h₁ U hU; obtain ⟨W, hW, hVW⟩ := h₂ V hV
  exact ⟨W, hW, hUV.trans hVW⟩

/-- Restriction of `RefinesOn` to a subset `A ⊆ B`. -/
theorem RefinesOn.anti_set {A B : Set X} {β α : Finset (Set X)} (hAB : A ⊆ B)
    (h : RefinesOn B β α) : RefinesOn A β α := fun U hU ↦ by
  obtain ⟨V, hV, hUV⟩ := h U hU
  exact ⟨V, hV, fun x hx ↦ ⟨(hUV ⟨hx.1, hAB hx.2⟩).1, hx.2⟩⟩

/-- Common join `α ∨ β = {U ∩ V | U ∈ α, V ∈ β}` of two finite collections of subsets. -/
noncomputable def coverJoin (α β : Finset (Set X)) : Finset (Set X) :=
  let := Classical.decEq (Set X)
  (α ×ˢ β).image fun p ↦ p.1 ∩ p.2

/-- Membership characterization for `coverJoin α β`. -/
@[simp, grind =] theorem mem_coverJoin_iff {α β : Finset (Set X)} {W : Set X} :
    W ∈ coverJoin α β ↔ ∃ U ∈ α, ∃ V ∈ β, U ∩ V = W := by
  classical
  simp only [coverJoin, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨U, V, ⟨hU, hV⟩, hW⟩ ↦ ⟨U, hU, V, hV, hW⟩,
    fun ⟨U, hU, V, hV, hW⟩ ↦ ⟨U, V, ⟨hU, hV⟩, hW⟩⟩

/-- `coverJoin α β` refines `α` on any set `A`. -/
theorem RefinesOn.coverJoin_left (A : Set X) (α β : Finset (Set X)) :
    RefinesOn A (coverJoin α β) α := fun W hW ↦ by
  obtain ⟨U, hU, _, _, rfl⟩ := mem_coverJoin_iff.mp hW
  exact ⟨U, hU, fun _ hx ↦ ⟨hx.1.1, hx.2⟩⟩

/-- `coverJoin α β` refines `β` on any set `A`. -/
theorem RefinesOn.coverJoin_right (A : Set X) (α β : Finset (Set X)) :
    RefinesOn A (coverJoin α β) β := fun W hW ↦ by
  obtain ⟨_, _, V, hV, rfl⟩ := mem_coverJoin_iff.mp hW
  exact ⟨V, hV, fun _ hx ↦ ⟨hx.1.2, hx.2⟩⟩

/-- Monotonicity of `coverJoin` under `RefinesOn`. -/
theorem RefinesOn.coverJoin {A : Set X} {α' α β' β : Finset (Set X)} (hα : RefinesOn A α' α)
    (hβ : RefinesOn A β' β) : RefinesOn A (coverJoin α' β') (coverJoin α β) := fun W hW ↦ by
  obtain ⟨U', hU', V', hV', rfl⟩ := mem_coverJoin_iff.mp hW
  obtain ⟨U, hU, hUU'⟩ := hα U' hU'; obtain ⟨V, hV, hVV'⟩ := hβ V' hV'
  exact ⟨U ∩ V, mem_coverJoin_iff.mpr ⟨U, hU, V, hV, rfl⟩,
    fun x hx ↦ ⟨⟨(hUU' ⟨hx.1.1, hx.2⟩).1, (hVV' ⟨hx.1.2, hx.2⟩).1⟩, hx.2⟩⟩

/-- Order $\mathrm{ord}(\alpha, A) = \sup_{x \in A} (\sum_{U \in \alpha} 1_U(x) - 1)$ of a finite
family `α` on `A`, taking the value `0` when `A = ∅`. -/
noncomputable def coverOrd (α : Finset (Set X)) (A : Set X) : ℕ :=
  let := Classical.propDecidable
  sSup (insert 0 ((fun x : A ↦ (α.filter fun U ↦ x.1 ∈ U).card - 1) '' Set.univ))

private lemma filter_mem_card_eq_ncard (α : Finset (Set X)) (x : X)
    [DecidablePred fun U : Set X ↦ x ∈ U] :
    (α.filter fun U ↦ x ∈ U).card = {U : Set X | U ∈ α ∧ x ∈ U}.ncard := by
  have hfin : {U : Set X | U ∈ α ∧ x ∈ U}.Finite := α.finite_toSet.subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]; congr 1; ext U; simp

private lemma bddAbove_coverOrd_set (α : Finset (Set X)) (A : Set X) :
    let := Classical.propDecidable
    BddAbove (insert 0 ((fun x : A ↦ (α.filter fun U ↦ x.1 ∈ U).card - 1) '' Set.univ)) := by
  classical
  refine ⟨α.card, ?_⟩
  rintro _ (rfl | ⟨x, _, rfl⟩)
  · exact Nat.zero_le _
  · exact (Nat.sub_le _ _).trans (Finset.card_filter_le α _)

/-- Characterization of `coverOrd α A ≤ d` via pointwise multiplicity `≤ d + 1` on `A`. -/
theorem coverOrd_le_iff {α : Finset (Set X)} {A : Set X} {d : ℕ} :
    coverOrd α A ≤ d ↔ ∀ x ∈ A, {U : Set X | U ∈ α ∧ x ∈ U}.ncard ≤ d + 1 := by
  classical
  dsimp only [coverOrd]
  rw [csSup_le_iff (bddAbove_coverOrd_set α A) (insert_nonempty _ _)]
  simp only [mem_insert_iff, mem_image, mem_univ, true_and, forall_eq_or_imp, Nat.zero_le,
    forall_exists_index, Subtype.forall, filter_mem_card_eq_ncard]
  exact ⟨fun h x hxA ↦ Nat.sub_le_iff_le_add.mp (h _ x hxA rfl),
    fun h _ x hxA hEq ↦ hEq ▸ Nat.sub_le_iff_le_add.mpr (h x hxA)⟩

/-- Upper bound on `coverOrd α A` from pointwise multiplicity `≤ d + 1` on `A`. -/
theorem coverOrd_le_of_forall (α : Finset (Set X)) (A : Set X) {d : ℕ}
    (h : ∀ x ∈ A, {U : Set X | U ∈ α ∧ x ∈ U}.ncard ≤ d + 1) : coverOrd α A ≤ d :=
  coverOrd_le_iff.mpr h

/-- On the empty set, `coverOrd α ∅ = 0`. -/
@[simp, grind =] theorem coverOrd_empty_set (α : Finset (Set X)) : coverOrd α ∅ = 0 :=
  Nat.eq_zero_of_le_zero (coverOrd_le_of_forall α ∅ fun _ hx ↦ hx.elim)

/-- The empty collection has `coverOrd ∅ A = 0`. -/
@[simp, grind =] theorem coverOrd_empty_cover (A : Set X) : coverOrd ∅ A = 0 :=
  Nat.eq_zero_of_le_zero (coverOrd_le_of_forall ∅ A fun _ _ ↦ by simp)

/-- Subset monotonicity of `coverOrd` in `A`. -/
theorem coverOrd_mono_set (α : Finset (Set X)) {A B : Set X} (hAB : A ⊆ B) :
    coverOrd α A ≤ coverOrd α B :=
  coverOrd_le_of_forall α A fun x hx ↦ coverOrd_le_iff.mp le_rfl x (hAB hx)

end CoverCombinatorics

section OpenCovers
variable {X : Type*} [TopologicalSpace X]

/-- A finite collection `α : Finset (Set X)` is a finite open cover of `A : Set X` when every
member of `α` is open in `X` and `A ⊆ ⋃ U ∈ α, U`. -/
def IsOpenCoverOn (A : Set X) (α : Finset (Set X)) : Prop :=
  (∀ U ∈ α, IsOpen U) ∧ A ⊆ ⋃ U ∈ α, U

/-- Definitional unfolding of `IsOpenCoverOn`. -/
theorem isOpenCoverOn_def (A : Set X) (α : Finset (Set X)) :
    IsOpenCoverOn A α = ((∀ U ∈ α, IsOpen U) ∧ A ⊆ ⋃ U ∈ α, U) := rfl

/-- Unfolding equivalence for `IsOpenCoverOn`. -/
@[simp, grind =] theorem isOpenCoverOn_iff {A : Set X} {α : Finset (Set X)} :
    IsOpenCoverOn A α ↔ (∀ U ∈ α, IsOpen U) ∧ A ⊆ ⋃ U ∈ α, U := Iff.rfl

/-- Every finite family of open sets covers `∅`. -/
theorem isOpenCoverOn_empty {α : Finset (Set X)} (hα : ∀ U ∈ α, IsOpen U) :
    IsOpenCoverOn (∅ : Set X) α :=
  ⟨hα, empty_subset _⟩

/-- Shrinking the covered set preserves `IsOpenCoverOn`. -/
theorem IsOpenCoverOn.mono {A B : Set X} {α : Finset (Set X)} (h : IsOpenCoverOn B α)
    (hAB : A ⊆ B) : IsOpenCoverOn A α :=
  ⟨h.1, hAB.trans h.2⟩

/-- `IsOpenCoverOn Set.univ α` iff all members of `α` are open and their union is `Set.univ`. -/
theorem isOpenCoverOn_univ_iff {α : Finset (Set X)} :
    IsOpenCoverOn Set.univ α ↔ (∀ U ∈ α, IsOpen U) ∧ (⋃ U ∈ α, U) = Set.univ :=
  ⟨fun h ↦ ⟨h.1, univ_subset_iff.mp h.2⟩, fun h ↦ ⟨h.1, h.2.ge⟩⟩

/-- The join of two finite open covers of `A` is a finite open cover of `A`. -/
theorem IsOpenCoverOn.coverJoin {A : Set X} {α β : Finset (Set X)} (hα : IsOpenCoverOn A α)
    (hβ : IsOpenCoverOn A β) : IsOpenCoverOn A (coverJoin α β) := by
  refine ⟨fun W hW ↦ ?_, fun x hxA ↦ ?_⟩
  · obtain ⟨U, hU, V, hV, rfl⟩ := mem_coverJoin_iff.mp hW
    exact (hα.1 U hU).inter (hβ.1 V hV)
  · obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (hα.2 hxA)
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (hβ.2 hxA)
    exact mem_iUnion₂.mpr ⟨U ∩ V, mem_coverJoin_iff.mpr ⟨U, hU, V, hV, rfl⟩, ⟨hxU, hxV⟩⟩

/-- Covering degree $\mathcal{D}(\alpha, A) = \min_{\beta \succ \alpha} \mathrm{ord}(\beta, A)$
over finite open covers `β` of `A` refining `α` on `A`. -/
noncomputable def coverDeg (α : Finset (Set X)) (A : Set X) : ℕ :=
  sInf {d : ℕ | ∃ β : Finset (Set X), IsOpenCoverOn A β ∧ RefinesOn A β α ∧ coverOrd β A ≤ d}

/-- Definitional formula for `coverDeg`. -/
theorem coverDeg_def (α : Finset (Set X)) (A : Set X) :
    coverDeg α A =
      sInf {d : ℕ | ∃ β : Finset (Set X), IsOpenCoverOn A β ∧ RefinesOn A β α ∧ coverOrd β A ≤ d} :=
  rfl

/-- Witnessing a finite open cover `β` of `A` refining `α` with `coverOrd β A ≤ d` bounds
`coverDeg α A ≤ d`. -/
theorem coverDeg_le_of_exists {α : Finset (Set X)} {A : Set X} {d : ℕ}
    (h : ∃ β : Finset (Set X), IsOpenCoverOn A β ∧ RefinesOn A β α ∧ coverOrd β A ≤ d) :
    coverDeg α A ≤ d :=
  Nat.sInf_le h

/-- If `α` admits some finite open refinement on `A`, then `coverDeg α A ≤ d` iff there exists
a finite open refinement `β` of `α` on `A` with `coverOrd β A ≤ d`. -/
theorem coverDeg_le_iff {α : Finset (Set X)} {A : Set X}
    (hne : ∃ β : Finset (Set X), IsOpenCoverOn A β ∧ RefinesOn A β α) {d : ℕ} :
    coverDeg α A ≤ d ↔
      ∃ β : Finset (Set X), IsOpenCoverOn A β ∧ RefinesOn A β α ∧ coverOrd β A ≤ d := by
  refine ⟨fun h ↦ ?_, coverDeg_le_of_exists⟩
  obtain ⟨β₀, hβ₀c, hβ₀r⟩ := hne
  obtain ⟨β, hβc, hβr, hβo⟩ :=
    Nat.sInf_mem (⟨coverOrd β₀ A, β₀, hβ₀c, hβ₀r, le_rfl⟩ :
      {n : ℕ | ∃ β, IsOpenCoverOn A β ∧ RefinesOn A β α ∧ coverOrd β A ≤ n}.Nonempty)
  exact ⟨β, hβc, hβr, hβo.trans h⟩

/-- Every finite open cover `α` of `A` satisfies `coverDeg α A ≤ coverOrd α A`. -/
theorem coverDeg_le_coverOrd {α : Finset (Set X)} {A : Set X} (hα : IsOpenCoverOn A α) :
    coverDeg α A ≤ coverOrd α A :=
  coverDeg_le_of_exists ⟨α, hα, RefinesOn.refl A α, le_rfl⟩

/-- Any collection `α` whose traces on `A` are open in `A` and cover `A` can be lifted to a
finite open cover `β` of `A` in `X` refining `α` with `coverOrd β A ≤ coverOrd α A`. -/
theorem exists_isOpenCoverOn_of_subspaceOpen {α : Finset (Set X)} {A : Set X}
    (hopen : ∀ U ∈ α, IsOpen ((Subtype.val : A → X) ⁻¹' U)) (hcov : A ⊆ ⋃ U ∈ α, U) :
    ∃ β : Finset (Set X), IsOpenCoverOn A β ∧ RefinesOn A β α ∧ coverOrd β A ≤ coverOrd α A := by
  classical
  have hlift : ∀ U : ↥α, ∃ W : Set X, IsOpen W ∧ (Subtype.val : A → X) ⁻¹' W =
      (Subtype.val : A → X) ⁻¹' U.1 := fun U ↦ isOpen_induced_iff.mp (hopen U.1 U.2)
  choose W hWo hWtr using hlift
  let β : Finset (Set X) := α.attach.image W
  have htrace_eq : ∀ U : ↥α, W U ∩ A = U.1 ∩ A := fun U ↦ by
    ext x; refine ⟨fun ⟨hxW, hxA⟩ ↦ ?_, fun ⟨hxU, hxA⟩ ↦ ?_⟩
    · have : (⟨x, hxA⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' W U := hxW
      rw [hWtr U] at this; exact ⟨this, hxA⟩
    · have : (⟨x, hxA⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' U.1 := hxU
      rw [← hWtr U] at this; exact ⟨this, hxA⟩
  refine ⟨β, ⟨fun V hV ↦ ?_, fun x hxA ↦ ?_⟩, fun V hV ↦ ?_,
    coverOrd_le_of_forall β A fun x hxA ↦ ?_⟩
  · obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hV; exact hWo U
  · obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (hcov hxA)
    have hxW : x ∈ W ⟨U, hU⟩ := (Set.ext_iff.mp (htrace_eq ⟨U, hU⟩) x).mpr ⟨hxU, hxA⟩ |>.1
    exact mem_iUnion₂.mpr ⟨W ⟨U, hU⟩, Finset.mem_image_of_mem W (Finset.mem_attach α ⟨U, hU⟩), hxW⟩
  · obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨U.1, U.2, (htrace_eq U).le⟩
  · let S : Set ↥α := {U : ↥α | x ∈ U.1}
    have himg : {V : Set X | V ∈ β ∧ x ∈ V} ⊆ W '' S := fun V ⟨hV, hxV⟩ ↦ by
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hV
      exact ⟨U, ((Set.ext_iff.mp (htrace_eq U) x).mp ⟨hxV, hxA⟩).1, rfl⟩
    have hS_inj : Set.InjOn Subtype.val S := fun _ _ _ _ h ↦ Subtype.ext h
    have hS_sub : Subtype.val '' S ⊆ {U : Set X | U ∈ α ∧ x ∈ U} := by
      rintro _ ⟨U, hxU, rfl⟩; exact ⟨U.2, hxU⟩
    have hfin : {U : Set X | U ∈ α ∧ x ∈ U}.Finite := α.finite_toSet.subset fun _ h ↦ h.1
    exact (Set.ncard_le_ncard himg ((S.toFinite).image W)).trans <|
      (Set.ncard_image_le S.toFinite).trans <|
        (hS_inj.ncard_image.symm.trans_le (Set.ncard_le_ncard hS_sub hfin)).trans
          (coverOrd_le_iff.mp le_rfl x hxA)

/-- Any subspace-open cover `α` of `A` satisfies `coverDeg α A ≤ coverOrd α A`. -/
theorem coverDeg_le_coverOrd_of_subspaceOpen {α : Finset (Set X)} {A : Set X}
    (hopen : ∀ U ∈ α, IsOpen ((Subtype.val : A → X) ⁻¹' U)) (hcov : A ⊆ ⋃ U ∈ α, U) :
    coverDeg α A ≤ coverOrd α A :=
  coverDeg_le_of_exists (exists_isOpenCoverOn_of_subspaceOpen hopen hcov)

/-- Refinement monotonicity of `coverDeg`: if `β` is a subspace-open cover of `A` refining `α` on
`A`, then `coverDeg α A ≤ coverDeg β A`. -/
theorem coverDeg_mono_refinement_of_subspaceOpen {A : Set X} {β α : Finset (Set X)}
    (hopen : ∀ U ∈ β, IsOpen ((Subtype.val : A → X) ⁻¹' U)) (hcov : A ⊆ ⋃ U ∈ β, U)
    (href : RefinesOn A β α) : coverDeg α A ≤ coverDeg β A := by
  obtain ⟨γ₀, hγ₀c, hγ₀r, _⟩ := exists_isOpenCoverOn_of_subspaceOpen hopen hcov
  obtain ⟨γ, hγc, hγr, hγo⟩ := Nat.sInf_mem
    (⟨coverOrd γ₀ A, γ₀, hγ₀c, hγ₀r, le_rfl⟩ :
      {d : ℕ | ∃ γ, IsOpenCoverOn A γ ∧ RefinesOn A γ β ∧ coverOrd γ A ≤ d}.Nonempty)
  exact coverDeg_le_of_exists ⟨γ, hγc, hγr.trans href, hγo⟩

/-- Refinement monotonicity of `coverDeg` for finite open covers `β` of `A`. -/
theorem coverDeg_mono_refinement {A : Set X} {β α : Finset (Set X)} (hβ : IsOpenCoverOn A β)
    (href : RefinesOn A β α) : coverDeg α A ≤ coverDeg β A :=
  coverDeg_mono_refinement_of_subspaceOpen (fun U hU ↦ (hβ.1 U hU).preimage continuous_subtype_val)
    hβ.2 href

/-- Covering degree on the empty set is `0`. -/
@[simp, grind =] theorem coverDeg_empty (α : Finset (Set X)) : coverDeg α ∅ = 0 :=
  Nat.eq_zero_of_le_zero <| coverDeg_le_of_exists
    ⟨∅, isOpenCoverOn_empty fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩

/-- If `A` has covering dimension at most `d` (`HasCoveringDimLE A d`), then every subspace-open
cover `α` of `A` satisfies `coverDeg α A ≤ d`. -/
theorem coverDeg_le_of_hasCoveringDimLE_subtype {A : Set X} {d : ℕ} (hdim : HasCoveringDimLE A d)
    {α : Finset (Set X)} (hopen : ∀ U ∈ α, IsOpen ((Subtype.val : A → X) ⁻¹' U))
    (hcov : A ⊆ ⋃ U ∈ α, U) : coverDeg α A ≤ d := by
  classical
  let e := α.equivFin
  let U' : Fin α.card → Set A := fun i ↦ (Subtype.val : A → X) ⁻¹' (e.symm i).1
  have hU'_cov : (⋃ i, U' i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (hcov x.2)
    exact mem_iUnion.mpr ⟨e ⟨U, hU⟩, by simpa [U'] using hxU⟩
  obtain ⟨V, hVo, hVs, hVc, hVk⟩ :=
    hdim α.card U' (fun i ↦ hopen _ (e.symm i).2) hU'_cov
  choose W hWo hWtr using fun i : Fin α.card ↦ isOpen_induced_iff.mp (hVo i)
  let β : Finset (Set X) := Finset.univ.image W
  refine coverDeg_le_of_exists ⟨β, ⟨fun Z hZ ↦ ?_, fun x hxA ↦ ?_⟩, fun Z hZ ↦ ?_,
    coverOrd_le_of_forall β A fun x hxA ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ; exact hWo i
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVc ▸ mem_univ (⟨x, hxA⟩ : A))
    rw [← hWtr i] at hxi
    exact mem_iUnion₂.mpr ⟨W i, Finset.mem_image_of_mem W (Finset.mem_univ i), hxi⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
    refine ⟨(e.symm i).1, (e.symm i).2, fun y ⟨hyW, hyA⟩ ↦ ⟨?_, hyA⟩⟩
    have hyV : (⟨y, hyA⟩ : A) ∈ V i := by rw [← hWtr i]; exact hyW
    exact hVs i hyV
  · let S : Set (Fin α.card) := {i : Fin α.card | (⟨x, hxA⟩ : A) ∈ V i}
    have himg : {Z : Set X | Z ∈ β ∧ x ∈ Z} ⊆ W '' S := fun Z ⟨hZ, hxZ⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
      refine ⟨i, ?_, rfl⟩
      change (⟨x, hxA⟩ : A) ∈ V i; rw [← hWtr i]; exact hxZ
    exact (Set.ncard_le_ncard himg (S.toFinite.image W)).trans
      ((Set.ncard_image_le S.toFinite).trans (hVk ⟨x, hxA⟩))

/-- If `A` is closed in `X` and `HasCoveringDimLE X d`, then `coverDeg α A ≤ d` for every
subspace-open cover `α` of `A`. -/
theorem coverDeg_le_of_hasCoveringDimLE {A : Set X} (hA : IsClosed A) {d : ℕ}
    (hdim : HasCoveringDimLE X d) {α : Finset (Set X)}
    (hopen : ∀ U ∈ α, IsOpen ((Subtype.val : A → X) ⁻¹' U)) (hcov : A ⊆ ⋃ U ∈ α, U) :
    coverDeg α A ≤ d :=
  coverDeg_le_of_hasCoveringDimLE_subtype (hA.hasCoveringDimLE hdim) hopen hcov

end OpenCovers

/-! ## Section 2: Cover Compatibility, Lemma 2.3, LW Proposition 2.4, and Subadditivity -/

section CompatibilityAndSubadditivity

/-- A map `f : X → Y` is `α`-compatible on `A : Set X` when there is a finite open cover `β` of
`f '' A` in `Y` such that `{f ⁻¹' V | V ∈ β}` refines `α` on `A`. -/
def IsMapCoverCompatible {X Y : Type*} [TopologicalSpace Y]
    (A : Set X) (α : Finset (Set X)) (f : X → Y) : Prop :=
  ∃ β : Finset (Set Y), IsOpenCoverOn (f '' A) β ∧
    ∀ V ∈ β, ∃ U ∈ α, f ⁻¹' V ∩ A ⊆ U ∩ A

/-- Definitional unfolding of `IsMapCoverCompatible`. -/
theorem isMapCoverCompatible_def {X Y : Type*} [TopologicalSpace Y]
    (A : Set X) (α : Finset (Set X)) (f : X → Y) :
    IsMapCoverCompatible A α f =
      (∃ β : Finset (Set Y), IsOpenCoverOn (f '' A) β ∧
        ∀ V ∈ β, ∃ U ∈ α, f ⁻¹' V ∩ A ⊆ U ∩ A) := rfl

/-- Unfolding equivalence for `IsMapCoverCompatible`. -/
@[simp, grind =] theorem isMapCoverCompatible_iff {X Y : Type*}
    [TopologicalSpace Y] {A : Set X} {α : Finset (Set X)} {f : X → Y} :
    IsMapCoverCompatible A α f ↔
      ∃ β : Finset (Set Y), IsOpenCoverOn (f '' A) β ∧
        ∀ V ∈ β, ∃ U ∈ α, f ⁻¹' V ∩ A ⊆ U ∩ A := Iff.rfl

/-- A function system `𝔙` is `α`-compatible when every `v ∈ 𝔙` is `α`-compatible on `v.source`. -/
def IsSystemCoverCompatible {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (α : Finset (Set X)) : Prop :=
  ∀ v ∈ 𝔙, IsMapCoverCompatible v.source α v

/-- Subset $\mathfrak{V}(\alpha) = \{v \in \mathfrak{V} \mid
v \text{ is } \alpha\text{-compatible}\}$ of maps in `𝔙` compatible with `α`. -/
def compatibleMaps {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (α : Finset (Set X)) : Set (PartialHomeomorph X X) :=
  {v ∈ 𝔙 | IsMapCoverCompatible v.source α v}

/-- `(X, 𝔙)` is `α`-compatible iff `compatibleMaps 𝔙 α = 𝔙`. -/
theorem isSystemCoverCompatible_iff_compatibleMaps_eq {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (α : Finset (Set X)) :
    IsSystemCoverCompatible 𝔙 α ↔ compatibleMaps 𝔙 α = 𝔙 :=
  ⟨fun h ↦ Set.ext fun v ↦ ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, h v hv⟩⟩,
    fun h v hv ↦ (Set.ext_iff.mp h v |>.mpr hv).2⟩

/-- **Lemma 2.3 (`\label{lem:comp}`, Lindenstrauss–Weiss Proposition 2.3)**: if `X` is compact,
`Y` is Hausdorff, `A ⊆ X` is closed, `f` is continuous on `A`, `α` is a finite open cover of `A`,
and every fiber `f ⁻¹' {y} ∩ A` (`y ∈ f '' A`) lies in some `U ∈ α`, then `f` is `α`-compatible on
`A`. -/
theorem isMapCoverCompatible_of_fiber_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace X] {A : Set X} (hA : IsClosed A)
    {f : X → Y} (hf : ContinuousOn f A) {α : Finset (Set X)} (hα : IsOpenCoverOn A α)
    (hfib : ∀ y ∈ f '' A, ∃ U ∈ α, f ⁻¹' {y} ∩ A ⊆ U) : IsMapCoverCompatible A α f := by
  classical
  choose U_of hU_mem hU_sub using fun p : ↥(f '' A) ↦ hfib p.1 p.2
  let K : ↥(f '' A) → Set X := fun p ↦ A \ U_of p
  have hK_comp : ∀ p : ↥(f '' A), IsCompact (K p) := fun p ↦
    (hA.sdiff (hα.1 _ (hU_mem p))).isCompact
  let V : ↥(f '' A) → Set Y := fun p ↦ (f '' K p)ᶜ
  have hV_open : ∀ p : ↥(f '' A), IsOpen (V p) := fun p ↦
    ((hK_comp p).image_of_continuousOn (hf.mono sdiff_subset)).isClosed.isOpen_compl
  have hp_mem_V : ∀ p : ↥(f '' A), p.1 ∈ V p := fun p ⟨x, ⟨hxA, hxU⟩, hfx⟩ ↦
    hxU (hU_sub p ⟨hfx, hxA⟩)
  have hV_pre : ∀ p : ↥(f '' A), f ⁻¹' V p ∩ A ⊆ U_of p ∩ A := fun p x ⟨hxV, hxA⟩ ↦ by
    refine ⟨by_contra fun hxU ↦ hxV ⟨x, ⟨hxA, hxU⟩, rfl⟩, hxA⟩
  obtain ⟨S, hScov⟩ := (hA.isCompact.image_of_continuousOn hf).elim_finite_subcover V hV_open
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hp_mem_V ⟨y, hy⟩⟩
  refine ⟨S.image V, ⟨fun W hW ↦ ?_, fun y hy ↦ ?_⟩, fun W hW ↦ ?_⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hW; exact hV_open p
  · obtain ⟨p, hpS, hyp⟩ := mem_iUnion₂.mp (hScov hy)
    exact mem_iUnion₂.mpr ⟨V p, Finset.mem_image_of_mem V hpS, hyp⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hW; exact ⟨U_of p, hU_mem p, hV_pre p⟩

private lemma hasCoveringDimLE_of_isOpen_pseudoMetric {Y : Type*} [PseudoMetricSpace Y]
    {G : Set Y} (hG : IsOpen G) {d : ℕ} (hdim : HasCoveringDimLE Y d) : HasCoveringDimLE G d := by
  by_cases hGu : G = Set.univ
  · subst hGu; exact (Homeomorph.Set.univ Y).hasCoveringDimLE d |>.mpr hdim
  · have hpos : ∀ y : G, 0 < Metric.infDist y.1 Gᶜ := fun y ↦
      (hG.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hGu)).mp
        (notMem_compl_iff.mpr y.2)
    let f : G → ℝ := fun y ↦ 1 / Metric.infDist y.1 Gᶜ
    have hf_cont : Continuous f :=
      continuous_const.div ((Metric.continuous_infDist_pt Gᶜ).comp continuous_subtype_val)
        fun y ↦ (hpos y).ne'
    have hf_nonneg : ∀ y : G, 0 ≤ f y := fun y ↦ div_nonneg zero_le_one (hpos y).le
    refine hasCoveringDimLE_of_closed_shells hf_cont hf_nonneg fun N ↦ ?_
    let S : Set G := {y : G | (N : ℝ) ≤ f y ∧ f y ≤ (N : ℝ) + 1}
    let K : Set Y := {y : Y | 1 / ((N : ℝ) + 1) ≤ Metric.infDist y Gᶜ}
    have hK_closed : IsClosed K := isClosed_le continuous_const (Metric.continuous_infDist_pt Gᶜ)
    have hK_sub_G : K ⊆ G := fun y hy ↦ by
      have hp : 0 < Metric.infDist y Gᶜ := lt_of_lt_of_le (by positivity) hy
      exact notMem_compl_iff.mp
        ((hG.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hGu)).mpr hp)
    let F : Set Y := K ∩ {y : Y | (N : ℝ) * Metric.infDist y Gᶜ ≤ 1}
    have hF_closed : IsClosed F :=
      hK_closed.inter (isClosed_le ((Metric.continuous_infDist_pt Gᶜ).const_mul (N : ℝ))
        continuous_const)
    have himg : (Subtype.val : G → Y) '' S = F := by
      ext y; constructor
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        have hp := hpos z
        refine ⟨?_, ?_⟩
        · change 1 / ((N : ℝ) + 1) ≤ Metric.infDist z.1 Gᶜ
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 ≤ ((N : ℝ) + 1) * Metric.infDist z.1 Gᶜ := (div_le_iff₀ hp).mp hz2
          linarith
        · exact (le_div_iff₀ hp).mp hz1
      · rintro ⟨hyK, hyN⟩
        have hyG : y ∈ G := hK_sub_G hyK
        have hp := hpos ⟨y, hyG⟩
        refine ⟨⟨y, hyG⟩, ⟨?_, ?_⟩, rfl⟩
        · exact (le_div_iff₀ hp).mpr hyN
        · change 1 / Metric.infDist y Gᶜ ≤ (N : ℝ) + 1
          rw [div_le_iff₀ hp]
          have h2 : 1 ≤ Metric.infDist y Gᶜ * ((N : ℝ) + 1) :=
            (div_le_iff₀ (by positivity)).mp hyK
          linarith
    exact ((Set.subtypeImageHomeomorph S).hasCoveringDimLE d).mpr
      (himg.symm ▸ (hF_closed.hasCoveringDimLE_of_subset inter_subset_left
        (hK_closed.hasCoveringDimLE hdim)))

/-- **Lindenstrauss–Weiss Proposition 2.4**: if `Y` is a pseudometric space with
`HasCoveringDimLE Y d`, `A ⊆ X` is closed, `f` is continuous on `A`, and `f` is `α`-compatible
on `A`, then `coverDeg α A ≤ d`. -/
theorem coverDeg_le_of_isMapCoverCompatible {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {A : Set X} (_hA : IsClosed A)
    {f : X → Y} (hf : ContinuousOn f A) {α : Finset (Set X)}
    (hcomp : IsMapCoverCompatible A α f) {d : ℕ} (hdim : HasCoveringDimLE Y d) :
    coverDeg α A ≤ d := by
  classical
  obtain ⟨β, hβcov, hβref⟩ := hcomp
  let G : Set Y := ⋃ V ∈ β, V
  have hG_open : IsOpen G := isOpen_biUnion fun V hV ↦ hβcov.1 V hV
  have hG_dim : HasCoveringDimLE G d := hasCoveringDimLE_of_isOpen_pseudoMetric hG_open hdim
  have hβ_sub : ∀ V ∈ β, IsOpen ((Subtype.val : G → Y) ⁻¹' V) := fun V hV ↦
    (hβcov.1 V hV).preimage continuous_subtype_val
  have hβ_covG : G ⊆ ⋃ V ∈ β, V := Subset.rfl
  have hγ_wit : d ∈ {n : ℕ | ∃ γ, IsOpenCoverOn G γ ∧ RefinesOn G γ β ∧ coverOrd γ G ≤ n} :=
    (coverDeg_le_iff (⟨β, ⟨hβcov.1, hβ_covG⟩, RefinesOn.refl G β⟩)).mp
      (coverDeg_le_of_hasCoveringDimLE_subtype hG_dim hβ_sub hβ_covG)
  obtain ⟨γ, hγc, hγr, hγo⟩ := Nat.sInf_mem ⟨d, hγ_wit⟩
  have hγo_d : coverOrd γ G ≤ d := hγo.trans (Nat.sInf_le hγ_wit)
  let fA : A → Y := A.domRestrict f
  have hfA_cont : Continuous fA := continuousOn_iff_continuous_domRestrict.mp hf
  have hlift : ∀ W : ↥γ, ∃ U' : Set X, IsOpen U' ∧
      (Subtype.val : A → X) ⁻¹' U' = fA ⁻¹' W.1 := fun W ↦
    isOpen_induced_iff.mp ((hγc.1 W.1 W.2).preimage hfA_cont)
  choose U' hU'o hU'tr using hlift
  let γ' : Finset (Set X) := γ.attach.image U'
  have hU'_mem_iff : ∀ (W : ↥γ) (x : X) (hxA : x ∈ A), x ∈ U' W ↔ f x ∈ W.1 := fun W x hxA ↦ by
    have : (⟨x, hxA⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' U' W ↔ (⟨x, hxA⟩ : A) ∈ fA ⁻¹' W.1 := by
      rw [hU'tr W]
    exact this
  refine coverDeg_le_of_exists ⟨γ', ⟨fun Z hZ ↦ ?_, fun x hxA ↦ ?_⟩, fun Z hZ ↦ ?_,
    coverOrd_le_of_forall γ' A fun x hxA ↦ ?_⟩
  · obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ; exact hU'o W
  · obtain ⟨W, hW, hfxW⟩ := mem_iUnion₂.mp (hγc.2 (hβcov.2 (mem_image_of_mem f hxA)))
    exact mem_iUnion₂.mpr ⟨U' ⟨W, hW⟩, Finset.mem_image_of_mem U' (Finset.mem_attach γ ⟨W, hW⟩),
      (hU'_mem_iff ⟨W, hW⟩ x hxA).mpr hfxW⟩
  · obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ
    obtain ⟨V, hV, hWV⟩ := hγr W.1 W.2
    obtain ⟨U, hU, hVU⟩ := hβref V hV
    refine ⟨U, hU, fun y ⟨hyU', hyA⟩ ↦ hVU ⟨?_, hyA⟩⟩
    exact (hWV ⟨(hU'_mem_iff W y hyA).mp hyU', hβcov.2 (mem_image_of_mem f hyA)⟩).1
  · let S : Set ↥γ := {W : ↥γ | f x ∈ W.1}
    have himg : {Z : Set X | Z ∈ γ' ∧ x ∈ Z} ⊆ U' '' S := fun Z ⟨hZ, hxZ⟩ ↦ by
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ
      exact ⟨W, (hU'_mem_iff W x hxA).mp hxZ, rfl⟩
    have hS_inj : Set.InjOn Subtype.val S := fun _ _ _ _ h ↦ Subtype.ext h
    have hS_sub : Subtype.val '' S ⊆ {W : Set Y | W ∈ γ ∧ f x ∈ W} := by
      rintro _ ⟨W, hfxW, rfl⟩; exact ⟨W.2, hfxW⟩
    have hfin : {W : Set Y | W ∈ γ ∧ f x ∈ W}.Finite := γ.finite_toSet.subset fun _ h ↦ h.1
    exact (Set.ncard_le_ncard himg ((S.toFinite).image U')).trans <|
      (Set.ncard_image_le S.toFinite).trans <|
        (hS_inj.ncard_image.symm.trans_le (Set.ncard_le_ncard hS_sub hfin)).trans
          (coverOrd_le_iff.mp hγo_d (f x) (hβcov.2 (mem_image_of_mem f hxA)))

private def simplexFaceSet (k : ℕ) (S : Finset (Fin k)) : Set (Fin k → ℝ) :=
  {u | (∀ i ∉ S, u i = 0) ∧ ∑ i : Fin k, u i = 1}

private lemma isClosed_simplexFaceSet (k : ℕ) (S : Finset (Fin k)) :
    IsClosed (simplexFaceSet k S) := by
  have heq : simplexFaceSet k S =
      (⋂ (i : Fin k) (_ : i ∉ S), {u : Fin k → ℝ | u i = 0}) ∩
        {u : Fin k → ℝ | ∑ i : Fin k, u i = 1} := by
    ext u; simp [simplexFaceSet]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun (_ : i ∉ S) ↦
    isClosed_eq (continuous_apply i) (continuous_const (y := (0 : ℝ)))).inter
    (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
      (continuous_const (y := (1 : ℝ))))

private lemma hasCoveringDimLE_simplexFaceSet_prod {k₁ k₂ : ℕ} (S : Finset (Fin k₁))
    (T : Finset (Fin k₂)) :
    HasCoveringDimLE (simplexFaceSet k₁ S ×ˢ simplexFaceSet k₂ T)
      ((S.card - 1) + (T.card - 1)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hemp : IsEmpty (simplexFaceSet k₁ ∅ ×ˢ simplexFaceSet k₂ T) :=
      ⟨fun ⟨⟨u, _⟩, hu, _⟩ ↦ by
        have h0 : ∀ i : Fin k₁, u i = 0 := fun i ↦ hu.1 i (Finset.notMem_empty i)
        have h1 : ∑ i : Fin k₁, u i = 1 := hu.2
        simp [h0] at h1⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have hemp : IsEmpty (simplexFaceSet k₁ S ×ˢ simplexFaceSet k₂ ∅) :=
      ⟨fun ⟨⟨_, v⟩, _, hv⟩ ↦ by
        have h0 : ∀ i : Fin k₂, v i = 0 := fun i ↦ hv.1 i (Finset.notMem_empty i)
        have h1 : ∑ i : Fin k₂, v i = 1 := hv.2
        simp [h0] at h1⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  let i₀ := hS.choose
  have hi₀ : i₀ ∈ S := hS.choose_spec
  let S' := S.erase i₀
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hi₀
  let j₀ := hT.choose
  have hj₀ : j₀ ∈ T := hT.choose_spec
  let T' := T.erase j₀
  have hT'_card : T'.card = T.card - 1 := Finset.card_erase_of_mem hj₀
  let invS : (S' → ℝ) → simplexFaceSet k₁ S := fun w ↦
    ⟨fun i ↦ if hi : i ∈ S' then w ⟨i, hi⟩ else if i = i₀ then 1 - ∑ a : S', w a else 0, by
      refine ⟨fun i hiS ↦ ?_, ?_⟩
      · have hiS' : i ∉ S' := fun h ↦ hiS (Finset.mem_of_mem_erase h)
        have hne : i ≠ i₀ := fun h ↦ hiS (h ▸ hi₀)
        simp [hiS', hne]
      · have hsplit : ∑ i : Fin k₁,
            (if hi : i ∈ S' then w ⟨i, hi⟩ else if i = i₀ then 1 - ∑ a : S', w a else 0) =
            (∑ a : S', w a) + (1 - ∑ a : S', w a) := by
          rw [← Finset.sum_subset (Finset.subset_univ (insert i₀ S'))]
          · rw [Finset.sum_insert (s := S') (Finset.notMem_erase i₀ S)]
            have h0 : i₀ ∉ S' := Finset.notMem_erase i₀ S
            simp only [h0, ↓reduceDIte, ↓reduceIte, ← Finset.sum_coe_sort S']
            rw [add_comm]; congr 1
            exact Finset.sum_congr rfl fun (a : S') _ ↦ dite_eq_left a.2
          · intro i _ hi_ins
            have hiS' : i ∉ S' := fun h ↦ hi_ins (Finset.mem_insert_of_mem h)
            have hne : i ≠ i₀ := fun h ↦ hi_ins (h ▸ Finset.mem_insert_self i₀ S')
            simp [hiS', hne]
        rw [hsplit]; ring⟩
  let eS : simplexFaceSet k₁ S ≃ₜ (S' → ℝ) :=
    { toFun := fun u i ↦ u.1 i.1
      invFun := invS
      left_inv := fun u ↦ by
        ext i; dsimp only [invS]
        by_cases hiS' : i ∈ S'
        · exact dite_eq_left hiS'
        · by_cases hne : i = i₀
          · rw [dite_eq_right hiS', ite_eq_left hne, hne]
            have hsum : ∑ j ∈ S, u.1 j = 1 := by
              rw [← u.2.2]; exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ u.2.1 j hj
            rw [← Finset.add_sum_erase S u.1 hi₀] at hsum
            have hcoe : (∑ a : S', u.1 a.1) = ∑ j ∈ S', u.1 j := Finset.sum_coe_sort S' u.1
            linarith
          · have hiS : i ∉ S := fun h ↦ hiS' (Finset.mem_erase.mpr ⟨hne, h⟩)
            rw [dite_eq_right hiS', ite_eq_right hne, u.2.1 i hiS]
      right_inv := fun w ↦ by ext ⟨i, hi⟩; exact dite_eq_left hi
      continuous_toFun := continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk
        (f := fun (w : S' → ℝ) (i : Fin k₁) ↦
          if hi : i ∈ S' then w ⟨i, hi⟩ else if i = i₀ then 1 - ∑ a : S', w a else 0)
        (continuous_pi fun i ↦ by
          by_cases hiS' : i ∈ S'
          · exact (continuous_apply ⟨i, hiS'⟩).congr fun w ↦ by simp [hiS']
          · by_cases hne : i = i₀
            · exact ((continuous_const (y := (1 : ℝ))).sub
                (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a)).congr fun w ↦ by
                  rw [dite_eq_right hiS', ite_eq_left hne]; rfl
            · exact (continuous_const (y := (0 : ℝ))).congr fun w ↦ by simp [hiS', hne])
        fun w ↦ (invS w).2 }
  let invT : (T' → ℝ) → simplexFaceSet k₂ T := fun w ↦
    ⟨fun j ↦ if hj : j ∈ T' then w ⟨j, hj⟩ else if j = j₀ then 1 - ∑ b : T', w b else 0, by
      refine ⟨fun j hjT ↦ ?_, ?_⟩
      · have hjT' : j ∉ T' := fun h ↦ hjT (Finset.mem_of_mem_erase h)
        have hne : j ≠ j₀ := fun h ↦ hjT (h ▸ hj₀)
        simp [hjT', hne]
      · have hsplit : ∑ j : Fin k₂,
            (if hj : j ∈ T' then w ⟨j, hj⟩ else if j = j₀ then 1 - ∑ b : T', w b else 0) =
            (∑ b : T', w b) + (1 - ∑ b : T', w b) := by
          rw [← Finset.sum_subset (Finset.subset_univ (insert j₀ T'))]
          · rw [Finset.sum_insert (s := T') (Finset.notMem_erase j₀ T)]
            have h0 : j₀ ∉ T' := Finset.notMem_erase j₀ T
            simp only [h0, ↓reduceDIte, ↓reduceIte, ← Finset.sum_coe_sort T']
            rw [add_comm]; congr 1
            exact Finset.sum_congr rfl fun (b : T') _ ↦ dite_eq_left b.2
          · intro j _ hj_ins
            have hjT' : j ∉ T' := fun h ↦ hj_ins (Finset.mem_insert_of_mem h)
            have hne : j ≠ j₀ := fun h ↦ hj_ins (h ▸ Finset.mem_insert_self j₀ T')
            simp [hjT', hne]
        rw [hsplit]; ring⟩
  let eT : simplexFaceSet k₂ T ≃ₜ (T' → ℝ) :=
    { toFun := fun v j ↦ v.1 j.1
      invFun := invT
      left_inv := fun v ↦ by
        ext j; dsimp only [invT]
        by_cases hjT' : j ∈ T'
        · exact dite_eq_left hjT'
        · by_cases hne : j = j₀
          · rw [dite_eq_right hjT', ite_eq_left hne, hne]
            have hsum : ∑ r ∈ T, v.1 r = 1 := by
              rw [← v.2.2]; exact Finset.sum_subset (Finset.subset_univ T) fun r _ hr ↦ v.2.1 r hr
            rw [← Finset.add_sum_erase T v.1 hj₀] at hsum
            have hcoe : (∑ b : T', v.1 b.1) = ∑ r ∈ T', v.1 r := Finset.sum_coe_sort T' v.1
            linarith
          · have hjT : j ∉ T := fun h ↦ hjT' (Finset.mem_erase.mpr ⟨hne, h⟩)
            rw [dite_eq_right hjT', ite_eq_right hne, v.2.1 j hjT]
      right_inv := fun w ↦ by ext ⟨j, hj⟩; exact dite_eq_left hj
      continuous_toFun := continuous_pi fun j ↦ (continuous_apply j.1).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk
        (f := fun (w : T' → ℝ) (j : Fin k₂) ↦
          if hj : j ∈ T' then w ⟨j, hj⟩ else if j = j₀ then 1 - ∑ b : T', w b else 0)
        (continuous_pi fun j ↦ by
          by_cases hjT' : j ∈ T'
          · exact (continuous_apply ⟨j, hjT'⟩).congr fun w ↦ by simp [hjT']
          · by_cases hne : j = j₀
            · exact ((continuous_const (y := (1 : ℝ))).sub
                (continuous_finsetSum Finset.univ fun b _ ↦ continuous_apply b)).congr fun w ↦ by
                  rw [dite_eq_right hjT', ite_eq_left hne]; rfl
            · exact (continuous_const (y := (0 : ℝ))).congr fun w ↦ by simp [hjT', hne])
        fun w ↦ (invT w).2 }
  let e₁ : S' ≃ Fin (S.card - 1) := S'.equivFin.trans (finCongr hS'_card)
  let e₂ : T' ≃ Fin (T.card - 1) := T'.equivFin.trans (finCongr hT'_card)
  let eProd : (simplexFaceSet k₁ S ×ˢ simplexFaceSet k₂ T) ≃ₜ
      (Fin ((S.card - 1) + (T.card - 1)) → ℝ) :=
    { toFun := fun p ↦ Fin.addCases (fun i ↦ eS ⟨p.1.1, p.2.1⟩ (e₁.symm i))
        (fun j ↦ eT ⟨p.1.2, p.2.2⟩ (e₂.symm j))
      invFun := fun w ↦
        ⟨(eS.symm fun a ↦ w (Fin.castAdd _ (e₁ a)), eT.symm fun b ↦ w (Fin.natAdd _ (e₂ b))),
          ⟨(eS.symm _).2, (eT.symm _).2⟩⟩
      left_inv := fun p ↦ by
        ext1; refine Prod.ext ?_ ?_
        · have harg : (fun a : S' ↦ Fin.addCases (fun i ↦ eS ⟨p.1.1, p.2.1⟩ (e₁.symm i))
              (fun j ↦ eT ⟨p.1.2, p.2.2⟩ (e₂.symm j)) (Fin.castAdd _ (e₁ a))) =
              eS ⟨p.1.1, p.2.1⟩ := funext fun a ↦ by simp
          change (eS.symm _).1 = p.1.1
          rw [harg]
          exact congrArg Subtype.val (eS.left_inv ⟨p.1.1, p.2.1⟩)
        · have harg : (fun b : T' ↦ Fin.addCases (fun i ↦ eS ⟨p.1.1, p.2.1⟩ (e₁.symm i))
              (fun j ↦ eT ⟨p.1.2, p.2.2⟩ (e₂.symm j)) (Fin.natAdd _ (e₂ b))) =
              eT ⟨p.1.2, p.2.2⟩ := funext fun b ↦ by simp
          change (eT.symm _).1 = p.1.2
          rw [harg]
          exact congrArg Subtype.val (eT.left_inv ⟨p.1.2, p.2.2⟩)
      right_inv := fun w ↦ funext fun k ↦ Fin.addCases
        (fun i ↦ by
          dsimp only
          rw [Fin.addCases_left]
          exact (congrFun (eS.right_inv _) (e₁.symm i)).trans (by simp))
        (fun j ↦ by
          dsimp only
          rw [Fin.addCases_right]
          exact (congrFun (eT.right_inv _) (e₂.symm j)).trans (by simp))
        k
      continuous_toFun := continuous_pi fun k ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · refine Continuous.congr
            (f := fun (p : ↥(simplexFaceSet k₁ S ×ˢ simplexFaceSet k₂ T)) ↦
              eS ⟨p.1.1, p.2.1⟩ (e₁.symm i))
            (((continuous_apply (e₁.symm i)).comp eS.continuous_toFun).comp
              (Continuous.subtype_mk
                (f := fun (p : ↥(simplexFaceSet k₁ S ×ˢ simplexFaceSet k₂ T)) ↦ p.1.1)
                (continuous_fst.comp continuous_subtype_val) fun p ↦ p.2.1))
            fun p ↦ by simp
        · refine Continuous.congr
            (f := fun (p : ↥(simplexFaceSet k₁ S ×ˢ simplexFaceSet k₂ T)) ↦
              eT ⟨p.1.2, p.2.2⟩ (e₂.symm j))
            (((continuous_apply (e₂.symm j)).comp eT.continuous_toFun).comp
              (Continuous.subtype_mk
                (f := fun (p : ↥(simplexFaceSet k₁ S ×ˢ simplexFaceSet k₂ T)) ↦ p.1.2)
                (continuous_snd.comp continuous_subtype_val) fun p ↦ p.2.2))
            fun p ↦ by simp
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp (eS.symm.continuous.comp
            (continuous_pi fun a ↦ continuous_apply _))).prodMk
          (continuous_subtype_val.comp (eT.symm.continuous.comp
            (continuous_pi fun b ↦ continuous_apply _)))) _ }
  exact (eProd.hasCoveringDimLE ((S.card - 1) + (T.card - 1))).mpr
    (hasCoveringDimLE_pi_real ((S.card - 1) + (T.card - 1)))

/-- **Subadditivity of covering degree**: for any `α, β : Finset (Set X)` on a pseudometric space
`X`, $\mathcal{D}(\alpha \vee \beta, A) \le \mathcal{D}(\alpha, A) + \mathcal{D}(\beta, A)$
whenever `α` and `β` admit finite open refinements on `A`. -/
theorem coverDeg_coverJoin_le {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {α β : Finset (Set X)}
    (hα_ne : ∃ α₀ : Finset (Set X), IsOpenCoverOn A α₀ ∧ RefinesOn A α₀ α)
    (hβ_ne : ∃ β₀ : Finset (Set X), IsOpenCoverOn A β₀ ∧ RefinesOn A β₀ β) :
    coverDeg (coverJoin α β) A ≤ coverDeg α A + coverDeg β A := by
  classical
  let d₁ := coverDeg α A
  let d₂ := coverDeg β A
  obtain ⟨α', hα'c, hα'r, hα'o⟩ := (coverDeg_le_iff hα_ne).mp (le_rfl : coverDeg α A ≤ d₁)
  obtain ⟨β', hβ'c, hβ'r, hβ'o⟩ := (coverDeg_le_iff hβ_ne).mp (le_rfl : coverDeg β A ≤ d₂)
  let W : Set X := (⋃ U ∈ α', U) ∩ (⋃ V ∈ β', V)
  have hW_open : IsOpen W :=
    (isOpen_biUnion fun U hU ↦ hα'c.1 U hU).inter (isOpen_biUnion fun V hV ↦ hβ'c.1 V hV)
  have hAW : A ⊆ W := subset_inter hα'c.2 hβ'c.2
  let e₁ := α'.equivFin
  let e₂ := β'.equivFin
  let U : Fin α'.card → Set W := fun i ↦ (Subtype.val : W → X) ⁻¹' (e₁.symm i).1
  let V : Fin β'.card → Set W := fun j ↦ (Subtype.val : W → X) ⁻¹' (e₂.symm j).1
  have hUo : ∀ i, IsOpen (U i) := fun i ↦ (hα'c.1 _ (e₁.symm i).2).preimage continuous_subtype_val
  have hVo : ∀ j, IsOpen (V j) := fun j ↦ (hβ'c.1 _ (e₂.symm j).2).preimage continuous_subtype_val
  have hUc : (⋃ i, U i) = Set.univ := Set.eq_univ_of_forall fun w ↦ by
    obtain ⟨U₀, hU₀, hwU₀⟩ := mem_iUnion₂.mp w.2.1
    exact mem_iUnion.mpr ⟨e₁ ⟨U₀, hU₀⟩, by simpa [U] using hwU₀⟩
  have hVc : (⋃ j, V j) = Set.univ := Set.eq_univ_of_forall fun w ↦ by
    obtain ⟨V₀, hV₀, hwV₀⟩ := mem_iUnion₂.mp w.2.2
    exact mem_iUnion.mpr ⟨e₂ ⟨V₀, hV₀⟩, by simpa [V] using hwV₀⟩
  let Y := (Fin α'.card → ℝ) × (Fin β'.card → ℝ)
  let Φ : W → Y := fun w ↦
    (fun i ↦ Metric.openCoverPartition U i w, fun j ↦ Metric.openCoverPartition V j w)
  have hΦ_cont : Continuous Φ :=
    (continuous_pi fun i ↦ Metric.continuous_openCoverPartition hUo hUc i).prodMk
      (continuous_pi fun j ↦ Metric.continuous_openCoverPartition hVo hVc j)
  let idxType := {p : Finset (Fin α'.card) × Finset (Fin β'.card) //
    p.1.card ≤ d₁ + 1 ∧ p.2.card ≤ d₂ + 1}
  let F : idxType → Set Y := fun p ↦ simplexFaceSet α'.card p.1.1 ×ˢ simplexFaceSet β'.card p.1.2
  let K : Set Y := ⋃ p : idxType, F p
  have hK_closed : IsClosed K :=
    isClosed_iUnion_of_finite fun p ↦
      (isClosed_simplexFaceSet α'.card p.1.1).prod (isClosed_simplexFaceSet β'.card p.1.2)
  have hK_dim : HasCoveringDimLE K (d₁ + d₂) := by
    let F' : idxType → Set K := fun p ↦ (Subtype.val : K → Y) ⁻¹' F p
    refine hasCoveringDimLE_of_finite_closed_cover (F := F')
      (fun p ↦ ((isClosed_simplexFaceSet _ _).prod (isClosed_simplexFaceSet _ _)).preimage
        continuous_subtype_val)
      (Set.eq_univ_of_forall fun y ↦ by
        obtain ⟨p, hp⟩ := mem_iUnion.mp y.2; exact mem_iUnion.mpr ⟨p, hp⟩)
      fun p ↦ ?_
    have hsub : F p ⊆ K := subset_iUnion F p
    refine ((Set.subtypePreimageHomeomorph hsub).hasCoveringDimLE (d₁ + d₂)).mpr ?_
    exact (hasCoveringDimLE_simplexFaceSet_prod p.1.1 p.1.2).mono
      (Nat.add_le_add (Nat.sub_le_iff_le_add.mpr p.2.1) (Nat.sub_le_iff_le_add.mpr p.2.2))
  have hΦ_maps : ∀ (x : X) (hx : x ∈ A), Φ ⟨x, hAW hx⟩ ∈ K := fun x hxA ↦ by
    let S : Finset (Fin α'.card) := Finset.univ.filter fun i ↦ x ∈ (e₁.symm i).1
    let T : Finset (Fin β'.card) := Finset.univ.filter fun j ↦ x ∈ (e₂.symm j).1
    have hScard : S.card ≤ d₁ + 1 := by
      rw [← Set.ncard_coe_finset S]
      have himg : (fun i : Fin α'.card ↦ (e₁.symm i).1) '' (S : Set (Fin α'.card)) ⊆
          {Z : Set X | Z ∈ α' ∧ x ∈ Z} := by
        rintro _ ⟨i, hiS, rfl⟩
        exact ⟨(e₁.symm i).2, (Finset.mem_filter.mp hiS).2⟩
      have hfin : {Z : Set X | Z ∈ α' ∧ x ∈ Z}.Finite := α'.finite_toSet.subset fun _ h ↦ h.1
      rw [← Set.ncard_image_of_injective _ fun i j hij ↦ e₁.symm.injective (Subtype.ext hij)]
      exact (Set.ncard_le_ncard himg hfin).trans (coverOrd_le_iff.mp hα'o x hxA)
    have hTcard : T.card ≤ d₂ + 1 := by
      rw [← Set.ncard_coe_finset T]
      have himg : (fun j : Fin β'.card ↦ (e₂.symm j).1) '' (T : Set (Fin β'.card)) ⊆
          {Z : Set X | Z ∈ β' ∧ x ∈ Z} := by
        rintro _ ⟨j, hjT, rfl⟩
        exact ⟨(e₂.symm j).2, (Finset.mem_filter.mp hjT).2⟩
      have hfin : {Z : Set X | Z ∈ β' ∧ x ∈ Z}.Finite := β'.finite_toSet.subset fun _ h ↦ h.1
      rw [← Set.ncard_image_of_injective _ fun i j hij ↦ e₂.symm.injective (Subtype.ext hij)]
      exact (Set.ncard_le_ncard himg hfin).trans (coverOrd_le_iff.mp hβ'o x hxA)
    refine mem_iUnion.mpr ⟨⟨(S, T), hScard, hTcard⟩, ⟨⟨fun i hiS ↦ ?_, ?_⟩, ⟨fun j hjT ↦ ?_, ?_⟩⟩⟩
    · refine (Metric.openCoverPartition_eq_zero_iff hUo hUc).mpr fun hxU ↦ hiS ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxU⟩
    · exact Metric.sum_openCoverPartition hUo hUc ⟨x, hAW hxA⟩
    · refine (Metric.openCoverPartition_eq_zero_iff hVo hVc).mpr fun hxV ↦ hjT ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxV⟩
    · exact Metric.sum_openCoverPartition hVo hVc ⟨x, hAW hxA⟩
  let O : Fin α'.card × Fin β'.card → Set Y := fun p ↦ {y : Y | 0 < y.1 p.1 ∧ 0 < y.2 p.2}
  let 𝒪 : Finset (Set Y) := Finset.univ.image O
  have h𝒪_open : ∀ Z ∈ 𝒪, IsOpen Z := fun Z hZ ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hZ
    exact (isOpen_lt continuous_const ((continuous_apply p.1).comp continuous_fst)).inter
      (isOpen_lt continuous_const ((continuous_apply p.2).comp continuous_snd))
  have h𝒪_cov : K ⊆ ⋃ Z ∈ 𝒪, Z := fun y hyK ↦ by
    obtain ⟨p, hp⟩ := mem_iUnion.mp hyK
    have hsum1 : ∑ i : Fin α'.card, y.1 i = 1 := hp.1.2
    have hsum2 : ∑ j : Fin β'.card, y.2 j = 1 := hp.2.2
    have hex1 : ∃ i : Fin α'.card, 0 < y.1 i := by
      by_contra! hle
      have : ∑ i : Fin α'.card, y.1 i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
      linarith
    have hex2 : ∃ j : Fin β'.card, 0 < y.2 j := by
      by_contra! hle
      have : ∑ j : Fin β'.card, y.2 j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hle j
      linarith
    obtain ⟨i, hi⟩ := hex1; obtain ⟨j, hj⟩ := hex2
    exact mem_iUnion₂.mpr ⟨O (i, j), Finset.mem_image_of_mem O (Finset.mem_univ (i, j)), ⟨hi, hj⟩⟩
  have hγK_wit :
      d₁ + d₂ ∈ {n : ℕ | ∃ γ, IsOpenCoverOn K γ ∧ RefinesOn K γ 𝒪 ∧ coverOrd γ K ≤ n} :=
    (coverDeg_le_iff ⟨𝒪, ⟨h𝒪_open, h𝒪_cov⟩, RefinesOn.refl K 𝒪⟩).mp
      (coverDeg_le_of_hasCoveringDimLE_subtype hK_dim
        (fun Z hZ ↦ (h𝒪_open Z hZ).preimage continuous_subtype_val) h𝒪_cov)
  obtain ⟨γ, hγc, hγr, hγo⟩ := Nat.sInf_mem ⟨d₁ + d₂, hγK_wit⟩
  have hγo_le : coverOrd γ K ≤ d₁ + d₂ := hγo.trans (Nat.sInf_le hγK_wit)
  let liftSet : Set Y → Set X := fun Z ↦ (Subtype.val : W → X) '' (Φ ⁻¹' Z)
  let γ' : Finset (Set X) := γ.image liftSet
  have hγ'_open : ∀ Z ∈ γ', IsOpen Z := fun Z hZ ↦ by
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hZ
    exact hW_open.isOpenMap_subtype_val _ ((hγc.1 G hG).preimage hΦ_cont)
  refine (coverDeg_mono_refinement (hα'c.coverJoin hβ'c) (hα'r.coverJoin hβ'r)).trans
    (coverDeg_le_of_exists ⟨γ', ⟨hγ'_open, fun x hxA ↦ ?_⟩, fun Z hZ ↦ ?_,
      coverOrd_le_of_forall γ' A fun x hxA ↦ ?_⟩)
  · obtain ⟨G, hG, hΦG⟩ := mem_iUnion₂.mp (hγc.2 (hΦ_maps x hxA))
    exact mem_iUnion₂.mpr ⟨liftSet G, Finset.mem_image_of_mem liftSet hG,
      ⟨⟨x, hAW hxA⟩, hΦG, rfl⟩⟩
  · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hZ
    obtain ⟨Z₀, hZ₀, hGZ₀⟩ := hγr G hG
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hZ₀
    refine ⟨(e₁.symm i).1 ∩ (e₂.symm j).1,
      mem_coverJoin_iff.mpr ⟨(e₁.symm i).1, (e₁.symm i).2, (e₂.symm j).1, (e₂.symm j).2, rfl⟩,
      fun y ⟨hyLift, hyA⟩ ↦ ?_⟩
    obtain ⟨w, hwΦ, rfl⟩ := hyLift
    have hwO := (hGZ₀ ⟨hwΦ, hΦ_maps w.1 hyA⟩).1
    exact ⟨⟨(Metric.openCoverPartition_pos_iff hUo hUc).mp hwO.1,
      (Metric.openCoverPartition_pos_iff hVo hVc).mp hwO.2⟩, hyA⟩
  · let S : Set (Set Y) := {G : Set Y | G ∈ γ ∧ Φ ⟨x, hAW hxA⟩ ∈ G}
    have himg : {Z : Set X | Z ∈ γ' ∧ x ∈ Z} ⊆ liftSet '' S := fun Z ⟨hZ, hxZ⟩ ↦ by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hZ
      obtain ⟨w, hwΦ, hwx⟩ := hxZ
      have hw_eq : w = ⟨x, hAW hxA⟩ := Subtype.ext hwx
      exact ⟨G, ⟨hG, hw_eq ▸ hwΦ⟩, rfl⟩
    have hfin : S.Finite := γ.finite_toSet.subset fun _ h ↦ h.1
    exact (Set.ncard_le_ncard himg (hfin.image liftSet)).trans <|
      (Set.ncard_image_le hfin).trans (coverOrd_le_iff.mp hγo_le _ (hΦ_maps x hxA))

/-- **Counterexample to the line-199 `max` typo on $[0, 1]^2$**: on `Q := Icc (0 : Fin 2 → ℝ) 1`,
for the two coordinate strip covers `α = {{x₀ < 2/3}, {x₀ > 1/3}}` and
`β = {{x₁ < 2/3}, {x₁ > 1/3}}`, `coverDeg α univ = 1`, `coverDeg β univ = 1`, and
`coverDeg (coverJoin α β) univ = 2 > max 1 1`. -/
theorem exists_coverDeg_coverJoin_gt_max :
    ∃ (α β : Finset (Set (Icc (0 : Fin 2 → ℝ) 1))),
      IsOpenCoverOn Set.univ α ∧ IsOpenCoverOn Set.univ β ∧
        coverDeg α Set.univ = 1 ∧ coverDeg β Set.univ = 1 ∧
        coverDeg (coverJoin α β) Set.univ = 2 ∧
        max (coverDeg α Set.univ) (coverDeg β Set.univ) < coverDeg (coverJoin α β) Set.univ := by
  classical
  let Q := Icc (0 : Fin 2 → ℝ) 1
  let U₀ : Set Q := {x : Q | x.1 0 < 2 / 3}
  let U₁ : Set Q := {x : Q | 1 / 3 < x.1 0}
  let V₀ : Set Q := {x : Q | x.1 1 < 2 / 3}
  let V₁ : Set Q := {x : Q | 1 / 3 < x.1 1}
  let α : Finset (Set Q) := {U₀, U₁}
  let β : Finset (Set Q) := {V₀, V₁}
  have hU₀ : IsOpen U₀ :=
    isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const
  have hU₁ : IsOpen U₁ :=
    isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  have hV₀ : IsOpen V₀ :=
    isOpen_lt ((continuous_apply 1).comp continuous_subtype_val) continuous_const
  have hV₁ : IsOpen V₁ :=
    isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val)
  have hα_cov : IsOpenCoverOn Set.univ α := ⟨by simp [α, hU₀, hU₁], fun x _ ↦ by
    rcases lt_or_ge (x.1 0) (2 / 3) with h | h
    · exact mem_iUnion₂.mpr ⟨U₀, by simp [α], h⟩
    · exact mem_iUnion₂.mpr ⟨U₁, by simp [α], by change 1 / 3 < x.1 0; linarith⟩⟩
  have hβ_cov : IsOpenCoverOn Set.univ β := ⟨by simp [β, hV₀, hV₁], fun x _ ↦ by
    rcases lt_or_ge (x.1 1) (2 / 3) with h | h
    · exact mem_iUnion₂.mpr ⟨V₀, by simp [β], h⟩
    · exact mem_iUnion₂.mpr ⟨V₁, by simp [β], by change 1 / 3 < x.1 1; linarith⟩⟩
  let x00 : Q := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x11 : Q := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hQ_conn : PreconnectedSpace Q :=
    Subtype.preconnectedSpace (convex_Icc (0 : Fin 2 → ℝ) 1).isPreconnected
  have hα_deg : coverDeg α Set.univ = 1 := by
    have hle : coverDeg α Set.univ ≤ 1 := (coverDeg_le_coverOrd hα_cov).trans
      (coverOrd_le_of_forall α Set.univ fun x _ ↦ by
        have hsub : {U : Set Q | U ∈ α ∧ x ∈ U} ⊆ (α : Set (Set Q)) := fun _ h ↦ h.1
        exact (Set.ncard_le_ncard hsub α.finite_toSet).trans
          ((Set.ncard_coe_finset α).le.trans (Finset.card_insert_le _ _)))
    refine le_antisymm hle (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
    obtain ⟨γ, hγc, hγr, hγo⟩ :=
      (coverDeg_le_iff ⟨α, hα_cov, RefinesOn.refl Set.univ α⟩).mp h0.le
    have hmult : ∀ x : Q, ∀ W₁ ∈ γ, ∀ W₂ ∈ γ, x ∈ W₁ → x ∈ W₂ → W₁ = W₂ :=
      fun x W₁ h₁ W₂ h₂ hx₁ hx₂ ↦ by
      by_contra hne
      have hpair : ({W₁, W₂} : Set (Set Q)) ⊆ {W : Set Q | W ∈ γ ∧ x ∈ W} := by
        rintro _ (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩
      have hcard := Set.ncard_le_ncard hpair (γ.finite_toSet.subset fun _ h ↦ h.1)
      rw [Set.ncard_pair hne] at hcard
      have := coverOrd_le_iff.mp hγo x (mem_univ x); omega
    obtain ⟨W₀, hW₀, hx00W₀⟩ := mem_iUnion₂.mp (hγc.2 (mem_univ x00))
    have hW₀_univ : W₀ = Set.univ := by
      refine (isClopen_iff.mp ⟨?_, hγc.1 W₀ hW₀⟩).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨x00, hx00W₀⟩)
      rw [← isOpen_compl_iff]
      have hcompl : W₀ᶜ = ⋃ (W ∈ γ) (_ : W ≠ W₀), W := by
        ext x; simp only [mem_compl_iff, mem_iUnion]
        refine ⟨fun hx ↦ ?_,
          fun ⟨W, hW, hne, hxW⟩ hxW₀ ↦ hne (hmult x W hW W₀ hW₀ hxW hxW₀)⟩
        obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (hγc.2 (mem_univ x))
        exact ⟨W, hW, fun h ↦ hx (h ▸ hxW), hxW⟩
      rw [hcompl]
      exact isOpen_biUnion fun W hW ↦ isOpen_iUnion fun (_ : W ≠ W₀) ↦ hγc.1 W hW
    obtain ⟨U, hU, hWU⟩ := hγr W₀ hW₀
    have hsubU : Set.univ ⊆ U := fun x _ ↦ (hWU ⟨hW₀_univ.symm ▸ mem_univ x, mem_univ x⟩).1
    simp only [α, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl
    · have : (1 : ℝ) < 2 / 3 := hsubU (mem_univ x11); norm_num at this
    · have : (1 / 3 : ℝ) < 0 := hsubU (mem_univ x00); norm_num at this
  have hβ_deg : coverDeg β Set.univ = 1 := by
    have hle : coverDeg β Set.univ ≤ 1 := (coverDeg_le_coverOrd hβ_cov).trans
      (coverOrd_le_of_forall β Set.univ fun x _ ↦ by
        have hsub : {V : Set Q | V ∈ β ∧ x ∈ V} ⊆ (β : Set (Set Q)) := fun _ h ↦ h.1
        exact (Set.ncard_le_ncard hsub β.finite_toSet).trans
          ((Set.ncard_coe_finset β).le.trans (Finset.card_insert_le _ _)))
    refine le_antisymm hle (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
    obtain ⟨γ, hγc, hγr, hγo⟩ :=
      (coverDeg_le_iff ⟨β, hβ_cov, RefinesOn.refl Set.univ β⟩).mp h0.le
    have hmult : ∀ x : Q, ∀ W₁ ∈ γ, ∀ W₂ ∈ γ, x ∈ W₁ → x ∈ W₂ → W₁ = W₂ :=
      fun x W₁ h₁ W₂ h₂ hx₁ hx₂ ↦ by
      by_contra hne
      have hpair : ({W₁, W₂} : Set (Set Q)) ⊆ {W : Set Q | W ∈ γ ∧ x ∈ W} := by
        rintro _ (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩
      have hcard := Set.ncard_le_ncard hpair (γ.finite_toSet.subset fun _ h ↦ h.1)
      rw [Set.ncard_pair hne] at hcard
      have := coverOrd_le_iff.mp hγo x (mem_univ x); omega
    obtain ⟨W₀, hW₀, hx00W₀⟩ := mem_iUnion₂.mp (hγc.2 (mem_univ x00))
    have hW₀_univ : W₀ = Set.univ := by
      refine (isClopen_iff.mp ⟨?_, hγc.1 W₀ hW₀⟩).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨x00, hx00W₀⟩)
      rw [← isOpen_compl_iff]
      have hcompl : W₀ᶜ = ⋃ (W ∈ γ) (_ : W ≠ W₀), W := by
        ext x; simp only [mem_compl_iff, mem_iUnion]
        refine ⟨fun hx ↦ ?_,
          fun ⟨W, hW, hne, hxW⟩ hxW₀ ↦ hne (hmult x W hW W₀ hW₀ hxW hxW₀)⟩
        obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (hγc.2 (mem_univ x))
        exact ⟨W, hW, fun h ↦ hx (h ▸ hxW), hxW⟩
      rw [hcompl]
      exact isOpen_biUnion fun W hW ↦ isOpen_iUnion fun (_ : W ≠ W₀) ↦ hγc.1 W hW
    obtain ⟨V, hV, hWV⟩ := hγr W₀ hW₀
    have hsubV : Set.univ ⊆ V := fun x _ ↦ (hWV ⟨hW₀_univ.symm ▸ mem_univ x, mem_univ x⟩).1
    simp only [β, Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl
    · have : (1 : ℝ) < 2 / 3 := hsubV (mem_univ x11); norm_num at this
    · have : (1 / 3 : ℝ) < 0 := hsubV (mem_univ x00); norm_num at this
  have hjoin_deg : coverDeg (coverJoin α β) Set.univ = 2 := by
    have hle : coverDeg (coverJoin α β) Set.univ ≤ 2 :=
      (coverDeg_coverJoin_le ⟨α, hα_cov, RefinesOn.refl _ _⟩
        ⟨β, hβ_cov, RefinesOn.refl _ _⟩).trans_eq (by omega)
    refine le_antisymm hle (by_contra fun hlt ↦ ?_)
    have hle1 : coverDeg (coverJoin α β) Set.univ ≤ 1 := by omega
    obtain ⟨γ, hγc, hγr, hγo⟩ :=
      (coverDeg_le_iff ⟨coverJoin α β, hα_cov.coverJoin hβ_cov, RefinesOn.refl _ _⟩).mp hle1
    let tag : ↥γ → Fin 2 × Fin 2 := fun W ↦
      let h := hγr W.1 W.2
      let Z := h.choose
      have hZ : Z ∈ coverJoin α β ∧ W.1 ∩ Set.univ ⊆ Z ∩ Set.univ := h.choose_spec
      have hZ' := mem_coverJoin_iff.mp hZ.1
      (if hZ'.choose = U₀ then 0 else 1, if hZ'.choose_spec.2.choose = V₀ then 0 else 1)
    have htag_sub : ∀ (W : ↥γ) (a b : Fin 2), tag W = (a, b) →
        W.1 ⊆ (if a = 0 then U₀ else U₁) ∩ (if b = 0 then V₀ else V₁) :=
      fun W a b htab x hxW ↦ by
      let h := hγr W.1 W.2
      let Z := h.choose
      have hZ : Z ∈ coverJoin α β ∧ W.1 ∩ Set.univ ⊆ Z ∩ Set.univ := h.choose_spec
      have hZ' := mem_coverJoin_iff.mp hZ.1
      let U := hZ'.choose
      have hUα : U ∈ α := hZ'.choose_spec.1
      let V := hZ'.choose_spec.2.choose
      have hVβ : V ∈ β := hZ'.choose_spec.2.choose_spec.1
      have hUVZ : U ∩ V = Z := hZ'.choose_spec.2.choose_spec.2
      have hxUV : x ∈ U ∩ V := hUVZ ▸ (hZ.2 ⟨hxW, mem_univ x⟩).1
      have ha : a = if U = U₀ then 0 else 1 := (Prod.mk.inj htab).1.symm
      have hb : b = if V = V₀ then 0 else 1 := (Prod.mk.inj htab).2.symm
      refine ⟨?_, ?_⟩
      · by_cases hU0 : U = U₀
        · rw [ha, ite_eq_left hU0, ite_eq_left rfl]
          exact hU0 ▸ hxUV.1
        · have hU1 : U = U₁ := by
            simp only [α, Finset.mem_insert, Finset.mem_singleton] at hUα
            exact hUα.resolve_left hU0
          rw [ha, ite_eq_right hU0, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
          exact hU1 ▸ hxUV.1
      · by_cases hV0 : V = V₀
        · rw [hb, ite_eq_left hV0, ite_eq_left rfl]
          exact hV0 ▸ hxUV.2
        · have hV1 : V = V₁ := by
            simp only [β, Finset.mem_insert, Finset.mem_singleton] at hVβ
            exact hVβ.resolve_left hV0
          rw [hb, ite_eq_right hV0, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
          exact hV1 ▸ hxUV.2
    let F : Fin 2 × Fin 2 → Set Q := fun p ↦ ⋃ (W : ↥γ) (_ : tag W = p), W.1
    have hF_open : ∀ p, IsOpen (F p) := fun p ↦
      isOpen_iUnion fun (W : ↥γ) ↦ isOpen_iUnion fun (_ : tag W = p) ↦ hγc.1 W.1 W.2
    have hF_cov : (⋃ p : Fin 2 × Fin 2, F p) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (hγc.2 (mem_univ x))
      exact mem_iUnion.mpr ⟨tag ⟨W, hW⟩, mem_iUnion₂.mpr ⟨⟨W, hW⟩, rfl, hxW⟩⟩
    have hF_no3 : ∀ x : Q, ∀ p₁ p₂ p₃ : Fin 2 × Fin 2,
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → x ∈ F p₁ → x ∈ F p₂ → ¬ x ∈ F p₃ :=
      fun x p₁ p₂ p₃ h12 h13 h23 hx₁ hx₂ hx₃ ↦ by
        obtain ⟨W₁, rfl, hxW₁⟩ := mem_iUnion₂.mp hx₁
        obtain ⟨W₂, hp₂, hxW₂⟩ := mem_iUnion₂.mp hx₂
        obtain ⟨W₃, hp₃, hxW₃⟩ := mem_iUnion₂.mp hx₃
        have hW12 : W₁.1 ≠ W₂.1 :=
          fun h ↦ h12 (by rw [← hp₂]; exact congrArg tag (Subtype.ext h))
        have hW13 : W₁.1 ≠ W₃.1 :=
          fun h ↦ h13 (by rw [← hp₃]; exact congrArg tag (Subtype.ext h))
        have hW23 : W₂.1 ≠ W₃.1 :=
          fun h ↦ h23 (by rw [← hp₂, ← hp₃]; exact congrArg tag (Subtype.ext h))
        have hsub3 : ({W₁.1, W₂.1, W₃.1} : Set (Set Q)) ⊆ {W : Set Q | W ∈ γ ∧ x ∈ W} := by
          rintro _ (rfl | rfl | rfl)
          · exact ⟨W₁.2, hxW₁⟩
          · exact ⟨W₂.2, hxW₂⟩
          · exact ⟨W₃.2, hxW₃⟩
        have hcard3 := Set.ncard_le_ncard hsub3 (γ.finite_toSet.subset fun _ h ↦ h.1)
        rw [Set.ncard_insert_of_notMem (by simp [hW12, hW13]), Set.ncard_pair hW23] at hcard3
        have := coverOrd_le_iff.mp hγo x (mem_univ x); omega
    let W : Fin 3 → Set Q := ![F (0, 0), F (1, 0), F (0, 1) ∪ F (1, 1)]
    have hW_open : ∀ i : Fin 3, IsOpen (W i) := fun i ↦ by
      fin_cases i
      · exact hF_open (0, 0)
      · exact hF_open (1, 0)
      · exact (hF_open (0, 1)).union (hF_open (1, 1))
    have hW_cov : (⋃ i : Fin 3, W i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨⟨a, b⟩, hxF⟩ := mem_iUnion.mp (hF_cov ▸ mem_univ x)
      fin_cases a <;> fin_cases b
      · exact mem_iUnion.mpr ⟨0, hxF⟩
      · exact mem_iUnion.mpr ⟨2, Or.inl hxF⟩
      · exact mem_iUnion.mpr ⟨1, hxF⟩
      · exact mem_iUnion.mpr ⟨2, Or.inr hxF⟩
    let Kpart : Fin 3 → Set Q := fun i ↦ {x : Q | (1 / 3 : ℝ) ≤ Metric.openCoverPartition W i x}
    have hKpart_closed : ∀ i : Fin 3, IsClosed (Kpart i) := fun i ↦
      isClosed_le (continuous_const (y := (1 / 3 : ℝ)))
        (Metric.continuous_openCoverPartition hW_open hW_cov i)
    have hKpart_sub : ∀ i : Fin 3, Kpart i ⊆ W i := fun i x hx ↦
      (Metric.openCoverPartition_pos_iff hW_open hW_cov).mp
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hx)
    have hKpart_cov : ∀ x : Q, ∃ i : Fin 3, x ∈ Kpart i := fun x ↦ by
      have hsum := Metric.sum_openCoverPartition hW_open hW_cov x
      rw [Fin.sum_univ_three] at hsum
      by_cases h0 : (1 / 3 : ℝ) ≤ Metric.openCoverPartition W 0 x
      · exact ⟨0, h0⟩
      · by_cases h1 : (1 / 3 : ℝ) ≤ Metric.openCoverPartition W 1 x
        · exact ⟨1, h1⟩
        · exact ⟨2, show (1 / 3 : ℝ) ≤ Metric.openCoverPartition W 2 x by linarith⟩
    let emb : kkmSimplex (Fin 3) → Q := fun w ↦
      ⟨![w.1 1 + (1 / 2 : ℝ) * w.1 2, w.1 2],
        ⟨fun j ↦ by
          fin_cases j
          · simp
            have h1 := w.2.1 1; have h2 := w.2.1 2; linarith
          · exact w.2.1 2,
         fun j ↦ by
          have hsum := w.2.2; rw [Fin.sum_univ_three] at hsum
          have h0 := w.2.1 0; have h1 := w.2.1 1; have h2 := w.2.1 2
          fin_cases j
          · simp; linarith
          · simp; linarith⟩⟩
    have hemb_cont : Continuous emb :=
      Continuous.subtype_mk
        (f := fun w : kkmSimplex (Fin 3) ↦
          (![w.1 1 + (1 / 2 : ℝ) * w.1 2, w.1 2] : Fin 2 → ℝ))
        (continuous_pi fun j ↦ by
          fin_cases j
          · exact ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).add
              ((continuous_const (y := (1 / 2 : ℝ))).mul
                ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val))
          · exact (continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
        fun w ↦ (emb w).2
    let C : Fin 3 → Set (Fin 3 → ℝ) := fun i ↦
      (Subtype.val : kkmSimplex (Fin 3) → Fin 3 → ℝ) '' (emb ⁻¹' Kpart i)
    have hC_closed : ∀ i : Fin 3, IsClosed (C i) := fun i ↦
      (((isCompact_iff_isCompact_univ.mp (isCompact_kkmSimplex (Fin 3))).of_isClosed_subset
        ((hKpart_closed i).preimage hemb_cont) (subset_univ _)).image
        continuous_subtype_val).isClosed
    have hC_ne : ∀ i : Fin 3, (C i).Nonempty := fun i ↦ by
      fin_cases i
      · let v₀ : Fin 3 → ℝ := ![1, 0, 0]
        have hv₀ : v₀ ∈ kkmSimplex (Fin 3) :=
          ⟨fun j ↦ by fin_cases j <;> norm_num [v₀], by simp [Fin.sum_univ_three, v₀]⟩
        have h1 : emb ⟨v₀, hv₀⟩ ∉ W 1 := fun h ↦ by
          have hlt : (1 / 3 : ℝ) < (emb ⟨v₀, hv₀⟩).1 0 :=
            (htag_sub _ 1 0 (mem_iUnion₂.mp h).choose_spec.1
              (mem_iUnion₂.mp h).choose_spec.2).1
          simp [emb, v₀] at hlt; norm_num at hlt
        have h2 : emb ⟨v₀, hv₀⟩ ∉ W 2 := by
          rintro (h | h)
          · have hlt : (1 / 3 : ℝ) < (emb ⟨v₀, hv₀⟩).1 1 :=
              (htag_sub _ 0 1 (mem_iUnion₂.mp h).choose_spec.1
                (mem_iUnion₂.mp h).choose_spec.2).2
            simp [emb, v₀] at hlt; norm_num at hlt
          · have hlt : (1 / 3 : ℝ) < (emb ⟨v₀, hv₀⟩).1 1 :=
              (htag_sub _ 1 1 (mem_iUnion₂.mp h).choose_spec.1
                (mem_iUnion₂.mp h).choose_spec.2).2
            simp [emb, v₀] at hlt; norm_num at hlt
        have hsum := Metric.sum_openCoverPartition hW_open hW_cov (emb ⟨v₀, hv₀⟩)
        rw [Fin.sum_univ_three,
          (Metric.openCoverPartition_eq_zero_iff hW_open hW_cov).mpr h1,
          (Metric.openCoverPartition_eq_zero_iff hW_open hW_cov).mpr h2] at hsum
        exact ⟨v₀, ⟨v₀, hv₀⟩, show (1 / 3 : ℝ) ≤ Metric.openCoverPartition W 0 _ by linarith, rfl⟩
      · let v₁ : Fin 3 → ℝ := ![0, 1, 0]
        have hv₁ : v₁ ∈ kkmSimplex (Fin 3) :=
          ⟨fun j ↦ by fin_cases j <;> norm_num [v₁], by simp [Fin.sum_univ_three, v₁]⟩
        have h0 : emb ⟨v₁, hv₁⟩ ∉ W 0 := fun h ↦ by
          have hlt : (emb ⟨v₁, hv₁⟩).1 0 < 2 / 3 :=
            (htag_sub _ 0 0 (mem_iUnion₂.mp h).choose_spec.1
              (mem_iUnion₂.mp h).choose_spec.2).1
          simp [emb, v₁] at hlt; norm_num at hlt
        have h2 : emb ⟨v₁, hv₁⟩ ∉ W 2 := by
          rintro (h | h)
          · have hlt : (1 / 3 : ℝ) < (emb ⟨v₁, hv₁⟩).1 1 :=
              (htag_sub _ 0 1 (mem_iUnion₂.mp h).choose_spec.1
                (mem_iUnion₂.mp h).choose_spec.2).2
            simp [emb, v₁] at hlt; norm_num at hlt
          · have hlt : (1 / 3 : ℝ) < (emb ⟨v₁, hv₁⟩).1 1 :=
              (htag_sub _ 1 1 (mem_iUnion₂.mp h).choose_spec.1
                (mem_iUnion₂.mp h).choose_spec.2).2
            simp [emb, v₁] at hlt; norm_num at hlt
        have hsum := Metric.sum_openCoverPartition hW_open hW_cov (emb ⟨v₁, hv₁⟩)
        rw [Fin.sum_univ_three,
          (Metric.openCoverPartition_eq_zero_iff hW_open hW_cov).mpr h0,
          (Metric.openCoverPartition_eq_zero_iff hW_open hW_cov).mpr h2] at hsum
        exact ⟨v₁, ⟨v₁, hv₁⟩, show (1 / 3 : ℝ) ≤ Metric.openCoverPartition W 1 _ by linarith, rfl⟩
      · let v₂ : Fin 3 → ℝ := ![0, 0, 1]
        have hv₂ : v₂ ∈ kkmSimplex (Fin 3) :=
          ⟨fun j ↦ by fin_cases j <;> norm_num [v₂], by simp [Fin.sum_univ_three, v₂]⟩
        have h0 : emb ⟨v₂, hv₂⟩ ∉ W 0 := fun h ↦ by
          have hlt : (emb ⟨v₂, hv₂⟩).1 1 < 2 / 3 :=
            (htag_sub _ 0 0 (mem_iUnion₂.mp h).choose_spec.1
              (mem_iUnion₂.mp h).choose_spec.2).2
          simp [emb, v₂] at hlt; norm_num at hlt
        have h1 : emb ⟨v₂, hv₂⟩ ∉ W 1 := fun h ↦ by
          have hlt : (emb ⟨v₂, hv₂⟩).1 1 < 2 / 3 :=
            (htag_sub _ 1 0 (mem_iUnion₂.mp h).choose_spec.1
              (mem_iUnion₂.mp h).choose_spec.2).2
          simp [emb, v₂] at hlt; norm_num at hlt
        have hsum := Metric.sum_openCoverPartition hW_open hW_cov (emb ⟨v₂, hv₂⟩)
        rw [Fin.sum_univ_three,
          (Metric.openCoverPartition_eq_zero_iff hW_open hW_cov).mpr h0,
          (Metric.openCoverPartition_eq_zero_iff hW_open hW_cov).mpr h1] at hsum
        exact ⟨v₂, ⟨v₂, hv₂⟩, show (1 / 3 : ℝ) ≤ Metric.openCoverPartition W 2 _ by linarith, rfl⟩
    have hC_cov : ∀ w ∈ kkmSimplex (Fin 3), ∃ i : Fin 3, 0 < w i ∧ w ∈ C i := fun w hw ↦ by
      obtain ⟨i, hiK⟩ := hKpart_cov (emb ⟨w, hw⟩)
      have hiW : emb ⟨w, hw⟩ ∈ W i := hKpart_sub i hiK
      have hsum := hw.2; rw [Fin.sum_univ_three] at hsum
      have hw0 := hw.1 0; have hw1 := hw.1 1; have hw2 := hw.1 2
      refine ⟨i, ?_, ⟨w, hw⟩, hiK, rfl⟩
      fin_cases i
      · obtain ⟨W₀, htag, hxW₀⟩ := mem_iUnion₂.mp hiW
        have hlt1 : w 1 + (1 / 2 : ℝ) * w 2 < 2 / 3 := (htag_sub W₀ 0 0 htag hxW₀).1
        have hlt2 : w 2 < 2 / 3 := (htag_sub W₀ 0 0 htag hxW₀).2
        dsimp; linarith
      · obtain ⟨W₁, htag, hxW₁⟩ := mem_iUnion₂.mp hiW
        have hgt1 : (1 / 3 : ℝ) < w 1 + (1 / 2 : ℝ) * w 2 :=
          (htag_sub W₁ 1 0 htag hxW₁).1
        have hlt2 : w 2 < 2 / 3 := (htag_sub W₁ 1 0 htag hxW₁).2
        dsimp; linarith
      · rcases hiW with h | h
        · obtain ⟨W₂, htag, hxW₂⟩ := mem_iUnion₂.mp h
          have hgt2 : (1 / 3 : ℝ) < w 2 := (htag_sub W₂ 0 1 htag hxW₂).2
          dsimp; linarith
        · obtain ⟨W₂, htag, hxW₂⟩ := mem_iUnion₂.mp h
          have hgt2 : (1 / 3 : ℝ) < w 2 := (htag_sub W₂ 1 1 htag hxW₂).2
          dsimp; linarith
    obtain ⟨w, hw, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hC_cov
    have hyW : ∀ i : Fin 3, emb ⟨w, hw⟩ ∈ W i := fun i ↦ by
      obtain ⟨w', hw', heq⟩ := hall i
      have hww' : w' = ⟨w, hw⟩ := Subtype.ext heq
      exact hKpart_sub i (hww' ▸ hw')
    rcases hyW 2 with h01 | h11
    · exact hF_no3 (emb ⟨w, hw⟩) (0, 0) (1, 0) (0, 1)
        (by decide) (by decide) (by decide) (hyW 0) (hyW 1) h01
    · exact hF_no3 (emb ⟨w, hw⟩) (0, 0) (1, 0) (1, 1)
        (by decide) (by decide) (by decide) (hyW 0) (hyW 1) h11
  exact ⟨α, β, hα_cov, hβ_cov, hα_deg, hβ_deg, hjoin_deg, by omega⟩

end CompatibilityAndSubadditivity

end Papers.arxiv_2604_11980
