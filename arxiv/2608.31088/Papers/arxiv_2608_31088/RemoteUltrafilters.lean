module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, "Extensions of Hindman's
   theorem via finite colorings of topological groups", arXiv:2608.31088,
   https://arxiv.org/abs/2608.31088. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2608_31088.Defs

import PaperLib.SetTheory.Descriptive.BernsteinSet
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.Perfect

/-!
# $J$-Remote Ultrafilters, Ideal Characteristics, and the Main Theorem

This module formalizes Section 2 of Serhii Bardyla, *Extensions of Hindman's theorem via finite
colorings of topological groups* (`arXiv:2608.31088`), including the full proof of the main
general partition theorem, under standard Lean axioms:

1. **$J$-remote ultrafilters and minimal idempotents**:
   - `nonempty_jRemoteUltrafilters_iff`: `\mathcal{R}_J(Y) ≠ ∅ ↔ ¬ IsJCompact J Y`.
   - `pure_mul_mem_jRemoteUltrafilters`, `mul_mem_jRemoteUltrafilters`,
     `isLeftIdeal_jRemoteUltrafilters`, and
     `exists_minimalIdempotentElem_mem_jRemoteUltrafilters`.
2. **Lower bounds on `\chi(J)`**:
   - `aleph_one_le_idealChi_of_isExhaustive`.
   - `exists_mul_subset_of_isCompact` and `boundingNumber_le_idealChi`.
3. **Main partition theorem**:
   - `exists_open_avoiding_monochromatic_finiteProducts` (and additive counterpart
     `exists_open_avoiding_monochromatic_finiteSums`), establishing conditions (i)--(vi) on any
     $T_1$ left topological group.

## Main declarations

- `Papers.arxiv_2608_31088.nonempty_jRemoteUltrafilters_iff`,
  `Papers.arxiv_2608_31088.pure_mul_mem_jRemoteUltrafilters`,
  `Papers.arxiv_2608_31088.mul_mem_jRemoteUltrafilters`,
  `Papers.arxiv_2608_31088.isLeftIdeal_jRemoteUltrafilters`,
  `Papers.arxiv_2608_31088.exists_minimalIdempotentElem_mem_jRemoteUltrafilters`,
  `Papers.arxiv_2608_31088.exists_minimalAddIdempotentElem_mem_jRemoteUltrafilters`,
  `not_exists_disjMinimalIdempotent_rightZeroSemigroup_mem_jRemoteUltrafilters`.
- `Papers.arxiv_2608_31088.aleph_one_le_idealChi_of_isExhaustive`,
  `Papers.arxiv_2608_31088.exists_mul_subset_of_isCompact`,
  `Papers.arxiv_2608_31088.isOuterOpenBasis_mul_of_isCompact`,
  `Papers.arxiv_2608_31088.exists_antitone_open_outer_basis_of_isCompact`,
  `Papers.arxiv_2608_31088.boundingNumber_le_idealChi`.
- `Papers.arxiv_2608_31088.exists_open_avoiding_monochromatic_finiteProducts`,
  `Papers.arxiv_2608_31088.exists_open_avoiding_monochromatic_finiteSums`,
  `Papers.arxiv_2608_31088.exists_nontrivial_remoteUltrafilter_witnesses`.

## Source correspondence

- `main__4_.tex`, Section 1 and Section 2
  (`\label{RJ}`, and the proof of `\label{main}` on lines 454--477).

## Formalization Notes

- `main__4_.tex`, line 372 & `\label{useful}` (lines 379--381):
  line 372 defines an idempotent ultrafilter `u` to be minimal via `(v * u = v ∨ u * v = v) → u = v`
  rather than the conjunctive Rees--Suschkewitsch condition (`v * u = v ∧ u * v = v → v = u`,
  `Semigroup.IsMinimalIdempotentElem`). Under the literal disjunctive wording, Corollary
  `\label{useful}` fails on infinite discrete right-zero (and left-zero) semigroups such as
  `Semigroup.RightZeroSemigroup ℕ`, verified in
  `not_exists_disjMinimalIdempotent_rightZeroSemigroup_mem_jRemoteUltrafilters`.
-/

public section

namespace Papers.arxiv_2608_31088

universe u

open Filter Set Topology
open scoped Cardinal Pointwise Topology

/-! ### 1. $J$-Remote Ultrafilters and Left Ideals in $\beta(S_d)$ -/

section JRemoteUltrafilters

/-- Characterization of nonemptiness of `jRemoteUltrafilters J Y`: `jRemoteUltrafilters J Y` is
nonempty if and only if `Y` is not `J`-compact in `X`. -/
theorem nonempty_jRemoteUltrafilters_iff {X : Type*} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} {Y : Set X} :
    (jRemoteUltrafilters J Y).Nonempty ↔ ¬ IsJCompact J Y := by
  constructor
  · rintro ⟨u, hu⟩ hcomp
    rw [mem_jRemoteUltrafilters_iff] at hu
    choose U hUu hUdisj using fun A : J ↦ hu A.1 A.2
    let φ : J → Set X := fun A ↦ (closure ((Subtype.val : Y → X) '' U A))ᶜ
    have hopen : ∀ A : J, IsOpen (φ A) := fun _ ↦ isClosed_closure.isOpen_compl
    have hsub : ∀ A : J, (A : Set X) ⊆ φ A := fun A ↦ (hUdisj A).subset_compl_left
    rw [isJCompact_def] at hcomp
    obtain ⟨F, hF⟩ := hcomp φ hopen hsub
    have hmem : (⋂ A ∈ F, U A) ∈ u := (Filter.biInter_finset_mem F).mpr fun A _ ↦ hUu A
    obtain ⟨y, hy⟩ := Ultrafilter.nonempty_of_mem hmem
    rcases Set.mem_iUnion₂.mp (hF y.2) with ⟨A, hAF, hyφ⟩
    have hycl : (y : X) ∈ closure ((Subtype.val : Y → X) '' U A) :=
      subset_closure ⟨y, (Set.mem_iInter₂.mp hy A hAF), rfl⟩
    exact hyφ hycl
  · intro hnot
    rw [isJCompact_def] at hnot
    push Not at hnot
    obtain ⟨φ, hopen, hsub, hnocov⟩ := hnot
    let s : Set (Set Y) := Set.range fun A : J ↦ (Subtype.val : Y → X) ⁻¹' (φ A)ᶜ
    let ℱ : Filter Y := Filter.generate s
    have hne : ℱ.NeBot := by
      refine Filter.generate_neBot_iff.mpr fun t hts htfin ↦ ?_
      let _ := htfin.fintype
      let F : Finset J := Finset.univ.image fun U : t ↦ (hts U.2).choose
      obtain ⟨y, hyY, hynot⟩ := Set.not_subset.mp (hnocov F)
      refine ⟨⟨y, hyY⟩, Set.mem_sInter.mpr fun U hUt ↦ ?_⟩
      have hspec : (Subtype.val : Y → X) ⁻¹' (φ (hts hUt).choose)ᶜ = U :=
        (hts hUt).choose_spec
      rw [← hspec, Set.mem_preimage]
      exact fun hyφ ↦ hynot (Set.mem_iUnion₂.mpr
        ⟨(hts hUt).choose, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨U, hUt⟩ : t)), hyφ⟩)
    let u : Ultrafilter Y := Ultrafilter.of ℱ
    refine ⟨u, mem_jRemoteUltrafilters_iff.mpr fun A hA ↦ ?_⟩
    let U : Set Y := (Subtype.val : Y → X) ⁻¹' (φ ⟨A, hA⟩)ᶜ
    have hUu : U ∈ u := Ultrafilter.of_le ℱ (Filter.mem_generate_of_mem ⟨⟨A, hA⟩, rfl⟩)
    refine ⟨U, hUu, ?_⟩
    have hcl : closure ((Subtype.val : Y → X) '' U) ⊆ (φ ⟨A, hA⟩)ᶜ :=
      closure_minimal (Set.image_preimage_subset (Subtype.val : Y → X) _)
        (hopen ⟨A, hA⟩).isClosed_compl
    exact Set.disjoint_left.mpr fun x hx hxa ↦ hcl hx (hsub ⟨A, hA⟩ hxa)

section SemigroupRemote

open scoped PaperLib.UltrafilterSemigroup

/-- Left translation by a principal ultrafilter `pure s` (`s : S`) preserves `jRemoteUltrafilters`
when left translations on `T` are closed maps and `J` is preimage-stable. -/
@[to_additive
  /-- Left addition by a principal ultrafilter `pure s` (`s : S`) preserves `jRemoteUltrafilters`
  when left translations on `T` are closed maps and `J` is additively preimage-stable. -/]
theorem pure_mul_mem_jRemoteUltrafilters {T : Type*} [Semigroup T] [TopologicalSpace T]
    (hmul : ∀ x : T, IsClosedMap (fun y : T ↦ x * y)) {J : Order.Ideal (Set T)}
    (hJ : IsPreimageStable J) {S : Subsemigroup T} (s : S)
    {u : Ultrafilter S} (hu : u ∈ jRemoteUltrafilters J S) :
    (pure s : Ultrafilter S) * u ∈ jRemoteUltrafilters J S := by
  rw [mem_jRemoteUltrafilters_iff] at hu ⊢
  rw [isPreimageStable_iff] at hJ
  intro A hA
  have hA₁ : (fun y : T ↦ (s : T) * y) ⁻¹' A ∈ J := hJ A hA s
  obtain ⟨U, hUu, hdisj⟩ := hu _ hA₁
  let B : Set S := (fun y : S ↦ s * y) '' U
  have hBmem : B ∈ (pure s : Ultrafilter S) * u := by
    rw [Ultrafilter.mem_pure_mul_iff]
    exact Filter.mem_of_superset hUu fun y hy ↦ ⟨y, hy, rfl⟩
  refine ⟨B, hBmem, ?_⟩
  have himg_sub : (Subtype.val : S → T) '' B ⊆
      (fun y : T ↦ (s : T) * y) '' closure ((Subtype.val : S → T) '' U) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y.1, subset_closure ⟨y, hy, rfl⟩, rfl⟩
  have hcl_closed :
      IsClosed ((fun y : T ↦ (s : T) * y) '' closure ((Subtype.val : S → T) '' U)) :=
    hmul s _ isClosed_closure
  have hcl_sub : closure ((Subtype.val : S → T) '' B) ⊆
      (fun y : T ↦ (s : T) * y) '' closure ((Subtype.val : S → T) '' U) :=
    closure_minimal himg_sub hcl_closed
  refine Set.disjoint_left.mpr fun x hx hxA ↦ ?_
  rcases hcl_sub hx with ⟨w, hw, rfl⟩
  exact Set.disjoint_left.mp hdisj hw hxA

/-- Left multiplication by an ultrafilter `u` containing a set `U` of cardinality strictly less
than `idealChi J` preserves `jRemoteUltrafilters J S`. -/
@[to_additive
  /-- Left addition by an ultrafilter `u` containing a set `U` of cardinality strictly less than
  `idealChi J` preserves `jRemoteUltrafilters J S`. -/]
theorem mul_mem_jRemoteUltrafilters {T : Type u} [Semigroup T] [TopologicalSpace T]
    (hmul : ∀ x : T, IsClosedMap (fun y : T ↦ x * y)) {J : Order.Ideal (Set T)}
    (hJ : IsPreimageStable J) {S : Subsemigroup T} {u v : Ultrafilter S} {U : Set S} (hUu : U ∈ u)
    (hUcard : #U < idealChi J) (hv : v ∈ jRemoteUltrafilters J S) :
    u * v ∈ jRemoteUltrafilters J S := by
  have hnotcond := not_idealChiCond_of_lt_idealChi hUcard
  rw [idealChiCond_iff] at hnotcond
  push Not at hnotcond
  rw [mem_jRemoteUltrafilters_iff]
  intro A hA
  obtain ⟨A', hA'J, hAA', hA'spec⟩ := hnotcond A hA
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_out (#U))
  let a : (#U).out → S := fun ξ ↦ (e ξ).1
  have hC_ex : ∀ ξ : (#U).out,
      ∃ D ∈ (pure (a ξ) : Ultrafilter S) * v,
        Disjoint (closure ((Subtype.val : S → T) '' D)) A' := fun ξ ↦
    mem_jRemoteUltrafilters_iff.mp
      (pure_mul_mem_jRemoteUltrafilters hmul hJ (a ξ) hv) A' hA'J
  choose D hDu hDdisj using hC_ex
  let C : (#U).out → Set T := fun ξ ↦ (closure ((Subtype.val : S → T) '' D ξ))ᶜ
  have hC_open : ∀ ξ, IsOpen (C ξ) ∧ A' ⊆ C ξ := fun ξ ↦
    ⟨isClosed_closure.isOpen_compl, (hDdisj ξ).subset_compl_left⟩
  obtain ⟨W, hW_open, hA'W, hWC⟩ := hA'spec C hC_open
  let E : Set S := (Subtype.val : S → T) ⁻¹' Wᶜ
  have hE_sub_u : ∀ ξ, E ∈ (pure (a ξ) : Ultrafilter S) * v := by
    intro ξ
    have hC_notMem : (Subtype.val : S → T) ⁻¹' C ξ ∉ (pure (a ξ) : Ultrafilter S) * v := by
      intro hmem
      obtain ⟨z, hzD, hzC⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem (hDu ξ) hmem)
      exact hzC (subset_closure ⟨z, hzD, rfl⟩)
    have hWC_notMem : (Subtype.val : S → T) ⁻¹' (W \ C ξ) ∉ (pure (a ξ) : Ultrafilter S) * v := by
      intro hmem
      have hrem := mem_jRemoteUltrafilters_iff.mp
        (pure_mul_mem_jRemoteUltrafilters hmul hJ (a ξ) hv) _ (hWC ξ)
      obtain ⟨R, hRu, hRdisj⟩ := hrem
      obtain ⟨z, hzR, hzWC⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hRu hmem)
      exact Set.disjoint_left.mp hRdisj (subset_closure ⟨z, hzR, rfl⟩) hzWC
    have hW_notMem : (Subtype.val : S → T) ⁻¹' W ∉ (pure (a ξ) : Ultrafilter S) * v := by
      intro hmem
      have hsub_cov : (Subtype.val : S → T) ⁻¹' W ⊆
          (Subtype.val : S → T) ⁻¹' (W \ C ξ) ∪ (Subtype.val : S → T) ⁻¹' C ξ := by
        intro z hz
        by_cases hzC : (z : T) ∈ C ξ
        · exact Or.inr hzC
        · exact Or.inl ⟨hz, hzC⟩
      rcases (Ultrafilter.union_mem_iff.mp (Filter.mem_of_superset hmem hsub_cov)) with
        h1 | h2
      · exact hWC_notMem h1
      · exact hC_notMem h2
    exact Ultrafilter.compl_mem_iff_notMem.mpr hW_notMem
  have hE_uv : E ∈ u * v := by
    rw [Ultrafilter.mem_mul_iff_leftPreimageSet]
    refine Filter.mem_of_superset hUu fun s hs ↦ ?_
    obtain ⟨ξ, hξ⟩ := e.surjective ⟨s, hs⟩
    have haξ : a ξ = s := congrArg Subtype.val hξ
    have hmem := hE_sub_u ξ
    rw [Ultrafilter.mem_pure_mul_iff, haξ] at hmem
    exact hmem
  refine ⟨E, hE_uv, ?_⟩
  have hcl_W : closure ((Subtype.val : S → T) '' E) ⊆ Wᶜ :=
    closure_minimal (Set.image_preimage_subset (Subtype.val : S → T) _) hW_open.isClosed_compl
  exact Set.disjoint_left.mpr fun x hx hxA ↦ hcl_W hx (hA'W (hAA' hxA))

/-- When `S` is not `J`-compact in `T` and `#S < idealChi J`, `jRemoteUltrafilters J S` is a left
ideal in `Ultrafilter S`. -/
@[to_additive isAddLeftIdeal_jRemoteUltrafilters
  /-- When `S` is not `J`-compact in `T` and `#S < idealChi J`, `jRemoteUltrafilters J S` is an
  additive left ideal in `Ultrafilter S`. -/]
theorem isLeftIdeal_jRemoteUltrafilters {T : Type u} [Semigroup T] [TopologicalSpace T]
    (hmul : ∀ x : T, IsClosedMap (fun y : T ↦ x * y)) {J : Order.Ideal (Set T)}
    (hJ : IsPreimageStable J) {S : Subsemigroup T} (hS : ¬ IsJCompact J (S : Set T))
    (hScard : #S < idealChi J) :
    Semigroup.IsLeftIdeal (Ultrafilter S) (jRemoteUltrafilters J S) := by
  refine ⟨nonempty_jRemoteUltrafilters_iff.mpr hS, fun p v hv ↦ ?_⟩
  have hcard : #(Set.univ : Set S) < idealChi J := by simpa [Cardinal.mk_univ] using hScard
  exact mul_mem_jRemoteUltrafilters hmul hJ Filter.univ_mem hcard hv

/-- When `S` is not `J`-compact in `T` and `#S < idealChi J`, there exists a `J`-remote minimal
idempotent ultrafilter on `S` (under the standard conjunctive Rees--Suschkewitsch minimality order
`v * u = v ∧ u * v = v → v = u`). -/
theorem exists_minimalIdempotentElem_mem_jRemoteUltrafilters {T : Type u} [Semigroup T]
    [TopologicalSpace T] (hmul : ∀ x : T, IsClosedMap (fun y : T ↦ x * y))
    {J : Order.Ideal (Set T)} (hJ : IsPreimageStable J) {S : Subsemigroup T}
    (hS : ¬ IsJCompact J (S : Set T)) (hScard : #S < idealChi J) :
    ∃ u ∈ jRemoteUltrafilters J S, Semigroup.IsMinimalIdempotentElem u := by
  obtain ⟨L, hLJ, hLmin⟩ := Semigroup.exists_isMinimalLeftIdeal_subset
    (isLeftIdeal_jRemoteUltrafilters hmul hJ hS hScard)
  obtain ⟨u, huL, huidem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hLmin
  exact ⟨u, hLJ huL, Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hLmin huL huidem⟩

/-- Additive counterpart of `exists_minimalIdempotentElem_mem_jRemoteUltrafilters`. -/
theorem exists_minimalAddIdempotentElem_mem_jRemoteUltrafilters {T : Type u} [AddSemigroup T]
    [TopologicalSpace T] (hadd : ∀ x : T, IsClosedMap (fun y : T ↦ x + y))
    {J : Order.Ideal (Set T)} (hJ : IsAddPreimageStable J) {S : AddSubsemigroup T}
    (hS : ¬ IsJCompact J (S : Set T)) (hScard : #S < idealChi J) :
    ∃ u ∈ jRemoteUltrafilters J S, AddSemigroup.IsMinimalIdempotentElem u := by
  have hL₀ := isAddLeftIdeal_jRemoteUltrafilters hadd hJ hS hScard
  let L : Set (Ultrafilter (Multiplicative S)) :=
    (Ultrafilter.multiplicativeHomeomorph S).symm ⁻¹' jRemoteUltrafilters J S
  have hL : Semigroup.IsLeftIdeal (Ultrafilter (Multiplicative S)) L :=
    (Ultrafilter.isLeftIdeal_preimage_multiplicativeHomeomorph_iff).mp hL₀
  obtain ⟨M, hML, hMmin⟩ := Semigroup.exists_isMinimalLeftIdeal_subset hL
  obtain ⟨v, hvM, hvidem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hMmin
  have hv_min : Semigroup.IsMinimalIdempotentElem v :=
    Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hMmin hvM hvidem
  refine ⟨(Ultrafilter.multiplicativeHomeomorph S).symm v, hML hvM, ?_⟩
  rw [Ultrafilter.isMinimalIdempotentElem_multiplicativeHomeomorph_iff,
    Homeomorph.apply_symm_apply]
  exact hv_min

private lemma exists_addIdempotent_mem_jRemoteUltrafilters {T : Type u} [AddSemigroup T]
    [TopologicalSpace T] (hadd : ∀ x : T, IsClosedMap (fun y : T ↦ x + y))
    {J : Order.Ideal (Set T)} (hJ : IsAddPreimageStable J) {S : AddSubsemigroup T}
    (hS : ¬ IsJCompact J (S : Set T)) (hScard : #S < idealChi J) :
    ∃ u ∈ jRemoteUltrafilters J S, u + u = u := by
  obtain ⟨u, huJ, humin⟩ :=
    exists_minimalAddIdempotentElem_mem_jRemoteUltrafilters hadd hJ hS hScard
  have hmul := (Ultrafilter.isMinimalIdempotentElem_multiplicativeHomeomorph_iff.mp
    humin).isIdempotentElem
  have hadd_eq : u + u = u := (Ultrafilter.multiplicativeHomeomorph S).injective <| by
    rw [Ultrafilter.multiplicativeHomeomorph_map_add]
    exact hmul
  exact ⟨u, huJ, hadd_eq⟩

@[to_additive existing exists_addIdempotent_mem_jRemoteUltrafilters]
private lemma exists_idempotent_mem_jRemoteUltrafilters {T : Type u} [Semigroup T]
    [TopologicalSpace T] (hmul : ∀ x : T, IsClosedMap (fun y : T ↦ x * y))
    {J : Order.Ideal (Set T)} (hJ : IsPreimageStable J) {S : Subsemigroup T}
    (hS : ¬ IsJCompact J (S : Set T)) (hScard : #S < idealChi J) :
    ∃ u ∈ jRemoteUltrafilters J S, u * u = u := by
  obtain ⟨u, huJ, humin⟩ :=
    exists_minimalIdempotentElem_mem_jRemoteUltrafilters hmul hJ hS hScard
  exact ⟨u, huJ, humin.isIdempotentElem⟩

/-- Counterexample showing that under the literal disjunctive minimal-idempotent definition
`v * u = v ∨ u * v = v → u = v`, there may exist no minimal idempotent ultrafilter on an infinite
discrete Hausdorff semigroup `T` with proper preimage-stable exhaustive ideal `J` and subsemigroup
`S` satisfying `#S < idealChi J` and `¬ IsJCompact J S`. -/
theorem not_exists_disjMinimalIdempotent_rightZeroSemigroup_mem_jRemoteUltrafilters :
    ∃ (τ : TopologicalSpace (Semigroup.RightZeroSemigroup ℕ)),
      @DiscreteTopology (Semigroup.RightZeroSemigroup ℕ) τ ∧
      ∃ (J : Order.Ideal (Set (Semigroup.RightZeroSemigroup ℕ)))
        (S : Subsemigroup (Semigroup.RightZeroSemigroup ℕ)),
        J.IsProper ∧
        (∀ x : Semigroup.RightZeroSemigroup ℕ,
          @IsClosedMap _ _ τ τ (fun y : Semigroup.RightZeroSemigroup ℕ ↦ x * y)) ∧
        IsPreimageStable J ∧
        @IsExhaustive _ τ J ∧
        ¬ @IsJCompact _ τ J (S : Set (Semigroup.RightZeroSemigroup ℕ)) ∧
        #S < @idealChi _ τ J ∧
        ¬ ∃ u : Ultrafilter S,
          u ∈ @jRemoteUltrafilters _ τ J S ∧ u * u = u ∧
          ∀ v : Ultrafilter S, v * v = v → (v * u = v ∨ u * v = v) → u = v := by
  let T := Semigroup.RightZeroSemigroup ℕ
  let _ : TopologicalSpace T := ⊥
  have _ : DiscreteTopology T := ⟨rfl⟩
  have _ : Infinite T :=
    Infinite.of_injective _ (Semigroup.RightZeroSemigroup.equiv ℕ).symm.injective
  let J : Order.Ideal (Set T) :=
    { carrier := {A : Set T | A.Finite}
      nonempty' := ⟨∅, Set.finite_empty⟩
      directed' := fun A hA B hB ↦ ⟨A ∪ B, hA.union hB, Set.subset_union_left,
        Set.subset_union_right⟩
      lower' := fun _ _ hAB hB ↦ hB.subset hAB }
  let S : Subsemigroup T := ⊤
  have hJprop : J.IsProper :=
    Order.Ideal.isProper_iff_top_notMem.mpr Set.infinite_univ
  have hclosed : ∀ x : T, IsClosedMap (fun y : T ↦ x * y) := fun _ A _ ↦ isClosed_discrete _
  have hpre : IsPreimageStable J := isPreimageStable_iff.mpr fun A hA x ↦ by
    have hpre_eq : (fun y : T ↦ x * y) ⁻¹' A = A := by
      ext y
      simp only [Set.mem_preimage]
      rw [Semigroup.RightZeroSemigroup.mul_eq]
    rwa [hpre_eq]
  let seq : ℕ → Set T := fun n ↦ {x : T | x.val ≤ n}
  have hseq_fin : ∀ n, (seq n).Finite := fun n ↦
    ((Finset.range (n + 1)).finite_toSet.image fun k ↦ ⟨k⟩).subset
      fun x (hx : x.val ≤ n) ↦ ⟨x.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hx), rfl⟩
  have hExh : IsExhaustive J := isExhaustive_iff.mpr ⟨seq, fun n ↦ ⟨hseq_fin n, isOpen_discrete _⟩,
    fun _ _ hmn _ hx ↦ le_trans hx hmn,
    Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨x.val, show x.val ≤ x.val from le_rfl⟩⟩
  have hBase : IsIdealBase J (Set.range seq) := isIdealBase_iff.mpr
    ⟨Set.range_subset_iff.mpr hseq_fin, fun A hA ↦ by
      let N : ℕ := hA.toFinset.sup Semigroup.RightZeroSemigroup.val
      refine ⟨seq N, ⟨N, rfl⟩, fun x hxA ↦ ?_⟩
      exact Finset.le_sup (f := Semigroup.RightZeroSemigroup.val) (hA.mem_toFinset.mpr hxA)⟩
  have hS_notJ : (S : Set T) ∉ J := Set.infinite_univ
  have hS_notJC : ¬ IsJCompact J (S : Set T) :=
    not_isJCompact_of_isIdealBase_open_of_notMem hBase (fun _ _ ↦ isOpen_discrete _) hS_notJ
  have hchi : idealChi J = Order.succ (#T) :=
    idealChi_eq_succ_of_isIdealBase_open hBase fun _ _ ↦ isOpen_discrete _
  have hScard : #S < idealChi J := by
    rw [hchi]
    exact (Cardinal.mk_set_le (S : Set T)).trans_lt (Order.lt_succ (#T))
  refine ⟨⊥, ⟨rfl⟩, J, S, hJprop, hclosed, hpre, hExh, hS_notJC, hScard, ?_⟩
  rintro ⟨u, -, -, hmin⟩
  have huniv_mul : ∀ p q : Ultrafilter S, p * q = q := fun p q ↦ by
    ext A
    rw [Ultrafilter.mem_mul_iff_leftPreimageSet]
    have hpreA : ∀ s : S, Set.leftPreimageSet s A = A := fun s ↦ by
      ext y
      change (s * y ∈ A) ↔ y ∈ A
      have hs : ((s * y : S) : T) = (y : T) := by
        rw [MulMemClass.coe_mul, Semigroup.RightZeroSemigroup.mul_eq]
      rw [show s * y = y from Subtype.ext hs]
    by_cases hAq : A ∈ q
    · have hset : {s : S | Set.leftPreimageSet s A ∈ q} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun s ↦ by simpa [hpreA s] using hAq
      rw [hset]
      exact iff_of_true Filter.univ_mem hAq
    · have hset : {s : S | Set.leftPreimageSet s A ∈ q} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ hAq (by simpa [hpreA s] using hs)
      rw [hset]
      exact iff_of_false Ultrafilter.empty_notMem hAq
  let p0 : Ultrafilter S := pure ⟨⟨0⟩, trivial⟩
  let p1 : Ultrafilter S := pure ⟨⟨1⟩, trivial⟩
  have hp0_idem : p0 * p0 = p0 := huniv_mul p0 p0
  have hp1_idem : p1 * p1 = p1 := huniv_mul p1 p1
  have hu0 : u = p0 := hmin p0 hp0_idem (Or.inr (huniv_mul u p0))
  have hu1 : u = p1 := hmin p1 hp1_idem (Or.inr (huniv_mul u p1))
  have h01 : p0 = p1 := hu0.symm.trans hu1
  have h01' : (0 : ℕ) = 1 :=
    congrArg (fun x : S ↦ (x : T).val) (Ultrafilter.pure_injective h01)
  omega

end SemigroupRemote

/-! ### 2. Lower Bounds on `\chi(J)` -/

/-- Every exhaustive ideal on an infinite space satisfies `ℵ₁ ≤ idealChi J`. -/
theorem aleph_one_le_idealChi_of_isExhaustive {X : Type u} [TopologicalSpace X] [Infinite X]
    {J : Order.Ideal (Set X)} (hJ : IsExhaustive J) : ℵ₁ ≤ idealChi J := by
  rw [Cardinal.aleph_one_le_iff]
  by_cases hex : ∃ κ : Cardinal.{u}, idealChiCond J κ
  · have hcond : idealChiCond J (idealChi J) := by
      rw [idealChi_def]
      split_ifs
      exact csInf_mem (s := {κ : Cardinal.{u} | idealChiCond J κ}) hex
    by_contra hle
    rw [not_lt] at hle
    rw [isExhaustive_iff] at hJ
    rw [idealChiCond_iff] at hcond
    obtain ⟨A, hAJ, hmono, hcov⟩ := hJ
    obtain ⟨B, hBJ, hBspec⟩ := hcond
    obtain ⟨U, hU, hWspec⟩ := hBspec B hBJ Subset.rfl
    by_cases hk0 : idealChi J = 0
    · obtain ⟨α, -⟩ := hWspec Set.univ isOpen_univ (Set.subset_univ B)
      have hne : Nonempty ((idealChi J).out) := ⟨α⟩
      rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out] at hne
      exact hne hk0
    · have hne : Nonempty ((idealChi J).out) :=
        Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact hk0)
      have hcnt : Countable ((idealChi J).out) :=
        Cardinal.mk_le_aleph0_iff.mp (by rw [Cardinal.mk_out]; exact hle)
      obtain ⟨f, hf⟩ := exists_surjective_nat ((idealChi J).out)
      let V : ℕ → Set X := fun n ↦ (⋂ i ≤ n, U (f i)) ∩ A n
      have hV_open : ∀ n, IsOpen (V n) := fun n ↦
        ((Set.finite_le_nat n).isOpen_biInter fun i _ ↦ (hU (f i)).1).inter (hAJ n).2
      let W : Set X := ⋃ n, V n
      have hW_open : IsOpen W := isOpen_iUnion hV_open
      have hBW : B ⊆ W := fun x hxB ↦ by
        obtain ⟨n, hn⟩ := Set.iUnion_eq_univ_iff.mp hcov x
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_iInter₂.mpr fun i _ ↦ (hU (f i)).2 hxB, hn⟩
      obtain ⟨α, hα⟩ := hWspec W hW_open hBW
      obtain ⟨n, hn⟩ := hf α
      have hdiff_sub : W \ U α ⊆ A n := by
        rintro x ⟨hxW, hxU⟩
        rcases Set.mem_iUnion.mp hxW with ⟨k, hkV⟩
        by_cases hkn : n ≤ k
        · exact False.elim (hxU (hn ▸ Set.mem_iInter₂.mp hkV.1 n hkn))
        · exact hmono (Nat.lt_of_not_ge hkn).le hkV.2
      exact hα (J.lower hdiff_sub (hAJ n).1)
  · rw [idealChi_def]
    split_ifs
    exact (Cardinal.aleph0_le_mk X).trans_lt (Order.lt_succ (#X))

/-- **Folklore compact outer-neighborhood separation**: in a topological group `G`, for any
countable neighborhood basis `U : ℕ → Set G` at `1`, any compact set `K ⊆ G`, and any open set
`W ⊇ K`, there exists `n` with `K * U n ⊆ W`. -/
@[to_additive
  /-- **Folklore compact outer-neighborhood separation (additive form)**: in a topological additive
  group `G`, for any countable neighborhood basis `U : ℕ → Set G` at `0`, any compact set
  `K ⊆ G`, and any open set `W ⊇ K`, there exists `n` with `K + U n ⊆ W`. -/]
theorem exists_mul_subset_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : ℕ → Set G} (hU_basis : (𝓝 (1 : G)).HasBasis (fun _ ↦ True) U)
    {K W : Set G} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ n : ℕ, K * U n ⊆ W := by
  obtain ⟨V, hV1, hKV⟩ := compact_open_separated_mul_right hK hW hKW
  obtain ⟨n, _, hnV⟩ := hU_basis.mem_iff.mp hV1
  exact ⟨n, (Set.mul_subset_mul_left hnV).trans hKV⟩

/-- Explicit outer open basis `{K * U n : n ∈ ℕ}` for a compact set `K` given an open countable
neighborhood basis `U : ℕ → Set G` at `1`. -/
@[to_additive
  /-- Explicit outer open basis `{K + U n : n ∈ ℕ}` for a compact set `K` given an open countable
  neighborhood basis `U : ℕ → Set G` at `0`. -/]
theorem isOuterOpenBasis_mul_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : ℕ → Set G} (hU_open : ∀ n, IsOpen (U n))
    (hU_basis : (𝓝 (1 : G)).HasBasis (fun _ ↦ True) U) (K : Set G) (hK : IsCompact K) :
    (∀ n, IsOpen (K * U n) ∧ K ⊆ K * U n) ∧
      ∀ W : Set G, IsOpen W → K ⊆ W → ∃ n : ℕ, K * U n ⊆ W :=
  ⟨fun n ↦ ⟨(hU_open n).mul_left, fun x hx ↦
      ⟨x, hx, 1, mem_of_mem_nhds (hU_basis.mem_of_mem trivial), mul_one x⟩⟩,
    fun _ hW hKW ↦ exists_mul_subset_of_isCompact hU_basis hK hW hKW⟩

/-- Every compact subset `K` of a first-countable topological group `G` admits an antitone
countable outer open basis `O : ℕ → Set G` (each `O n` open and containing `K`). -/
@[to_additive exists_antitone_open_outer_basis_of_isCompact_add
  /-- Every compact subset `K` of a first-countable topological additive group `G` admits an
  antitone countable outer open basis `O : ℕ → Set G` (each `O n` open and containing `K`). -/]
theorem exists_antitone_open_outer_basis_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [FirstCountableTopology G] (K : Set G) (hK : IsCompact K) :
    ∃ O : ℕ → Set G, (∀ n, IsOpen (O n) ∧ K ⊆ O n) ∧ Antitone O ∧
      ∀ W : Set G, IsOpen W → K ⊆ W → ∃ n, O n ⊆ W := by
  obtain ⟨u, hu_basis, _⟩ := IsTopologicalGroup.exists_antitone_basis_nhds_one G
  let U : ℕ → Set G := fun n ↦ interior (u n)
  have hU_open : ∀ n, IsOpen (U n) := fun _ ↦ isOpen_interior
  have hU_one : ∀ n, (1 : G) ∈ U n := fun n ↦
    mem_interior_iff_mem_nhds.mpr (hu_basis.toHasBasis.mem_of_mem trivial)
  have hU_anti : Antitone U := fun _ _ hmn ↦ interior_mono (hu_basis.antitone hmn)
  have hU_basis : (𝓝 (1 : G)).HasBasis (fun _ ↦ True) U :=
    ⟨fun t ↦ ⟨fun ht ↦ let ⟨n, _, hn⟩ := hu_basis.toHasBasis.mem_iff.mp ht
        ⟨n, trivial, interior_subset.trans hn⟩,
      fun ⟨n, _, hn⟩ ↦ Filter.mem_of_superset ((hU_open n).mem_nhds (hU_one n)) hn⟩⟩
  obtain ⟨hOpen, hCov⟩ := isOuterOpenBasis_mul_of_isCompact hU_open hU_basis K hK
  exact ⟨fun n ↦ K * U n, hOpen, fun _ _ hmn ↦ Set.mul_subset_mul_left (hU_anti hmn), hCov⟩

@[to_additive perfectSpace_of_not_discreteTopology_add]
private lemma perfectSpace_of_not_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (hnd : ¬ DiscreteTopology G) : PerfectSpace G := by
  refine perfectSpace_iff_forall_not_isolated.mpr fun x ↦ ?_
  have hne1 : (𝓝[≠] (1 : G)).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    apply hnd
    apply discreteTopology_of_isOpen_singleton_one
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    simpa [nhdsWithin, Filter.inf_principal_eq_bot] using hbot
  rw [← mul_one x, ← Filter.map_mul_left_nhdsNE]
  exact hne1.map _

@[to_additive]
private lemma card_eq_continuum_of_polishGroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] (hnd : ¬ DiscreteTopology G) :
    #G = Cardinal.continuum.{u} := by
  have _ : PerfectSpace G := perfectSpace_of_not_discreteTopology hnd
  have hnc : ¬ (Set.univ : Set G).Countable :=
    TauCeti.not_countable_of_mem_residual Filter.univ_mem
  simpa only [Cardinal.mk_univ] using
    Descriptive.card_eq_continuum_of_isClosed_not_countable isClosed_univ hnc

/-- Lower bound `Cardinal.lift.{u} Cardinal.boundingNumber ≤ idealChi J` for ideals on non-discrete
Polish topological groups admitting a `σ`-compact base and an open `J`-exhaustion swallowing every
compact set. -/
@[to_additive boundingNumber_le_idealChi_of_isTopologicalAddGroup
  /-- Lower bound `Cardinal.lift.{u} Cardinal.boundingNumber ≤ idealChi J` for ideals on
  non-discrete Polish additive topological groups admitting a `σ`-compact base and an open
  `J`-exhaustion swallowing every compact set. -/]
theorem boundingNumber_le_idealChi {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] (hnd : ¬ DiscreteTopology G)
    (J : Order.Ideal (Set G))
    (hBase : ∃ ℬ : Set (Set G), IsIdealBase J ℬ ∧ ∀ B ∈ ℬ, IsSigmaCompact B)
    (hV : ∃ V : ℕ → Set G, (∀ n, V n ∈ J ∧ IsOpen (V n)) ∧ (⋃ n, V n) = Set.univ ∧
      ∀ K, IsCompact K → ∃ n, K ⊆ V n) :
    Cardinal.lift.{u} Cardinal.boundingNumber ≤ idealChi J := by
  classical
  by_cases hex : ∃ κ : Cardinal.{u}, idealChiCond J κ
  · by_contra hlt
    rw [not_le] at hlt
    have hcond : idealChiCond J (idealChi J) := by
      rw [idealChi_def]
      split_ifs
      exact csInf_mem (s := {κ : Cardinal.{u} | idealChiCond J κ}) hex
    rw [idealChiCond_iff] at hcond
    obtain ⟨A, hAJ, hspec⟩ := hcond
    obtain ⟨ℬ, hℬ, hℬσ⟩ := hBase
    rw [isIdealBase_iff] at hℬ
    obtain ⟨B, hBℬ, hAB⟩ := hℬ.2 A hAJ
    have hBJ : B ∈ J := hℬ.1 hBℬ
    obtain ⟨Bseq, hBcomp, hBcov⟩ := hℬσ B hBℬ
    obtain ⟨V, hVJ, _, hVcomp⟩ := hV
    choose t ht using fun i ↦ hVcomp (Bseq i) (hBcomp i)
    choose O hO_open hO_anti hO_basis using fun i ↦
      exists_antitone_open_outer_basis_of_isCompact (Bseq i) (hBcomp i)
    let U : ℕ → ℕ → Set G := fun i n ↦ O i n ∩ V (t i)
    have hU_open : ∀ i n, IsOpen (U i n) := fun i n ↦ (hO_open i n).1.inter (hVJ (t i)).2
    have hU_sub : ∀ i n, Bseq i ⊆ U i n := fun i n ↦ Set.subset_inter (hO_open i n).2 (ht i)
    have hU_anti : ∀ i, Antitone (U i) := fun i _ _ hmn ↦
      Set.inter_subset_inter_left _ (hO_anti i hmn)
    obtain ⟨Q, hQ, hWspec⟩ := hspec B hBJ hAB
    have hf_ex : ∀ (α : (idealChi J).out) (i : ℕ), ∃ n, U i n ⊆ Q α := fun α i ↦ by
      obtain ⟨n, hn⟩ := hO_basis i (Q α) (hQ α).1
        ((Set.subset_iUnion Bseq i).trans (hBcov.le.trans (hQ α).2))
      exact ⟨n, Set.inter_subset_left.trans hn⟩
    let f : (idealChi J).out → ℕ → ℕ := fun α i ↦ (hf_ex α i).choose
    let ℱ : Set (ℕ → ℕ) := Set.range f
    have hℱ_lift : Cardinal.lift.{u} (#ℱ) < Cardinal.lift.{u} Cardinal.boundingNumber :=
      ((Cardinal.mk_range_le_lift (f := f)).trans_eq
        (by rw [Cardinal.mk_out, Cardinal.lift_uzero])).trans_lt hlt
    have hℱ_card : #ℱ < Cardinal.boundingNumber := Cardinal.lift_lt.mp hℱ_lift
    obtain ⟨g, hg⟩ := (Topology.isEventuallyBoundedSeq_iff).mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hℱ_card)
    let W : Set G := ⋃ i, U i (g i)
    have hW_open : IsOpen W := isOpen_iUnion fun i ↦ hU_open i (g i)
    have hBW : B ⊆ W := by
      rw [← hBcov]
      exact Set.iUnion_mono fun i ↦ hU_sub i (g i)
    obtain ⟨α, hα⟩ := hWspec W hW_open hBW
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hg (f α) ⟨α, rfl⟩)
    have hdiff_sub : W \ Q α ⊆ ⋃ i ∈ Finset.range k, V (t i) := by
      rintro x ⟨hxW, hxQ⟩
      rcases Set.mem_iUnion.mp hxW with ⟨i, hxi⟩
      by_cases hik : k ≤ i
      · have hU_sub_Q : U i (g i) ⊆ Q α :=
          (hU_anti i (hk i hik)).trans (hf_ex α i).choose_spec
        exact False.elim (hxQ (hU_sub_Q hxi))
      · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_of_not_ge hik), hxi.2⟩
    have hfin_mem : (⋃ i ∈ Finset.range k, V (t i)) ∈ J := by
      change (⨆ i ∈ Finset.range k, V (t i)) ∈ J
      rw [Order.Ideal.biSup_finset_mem_iff]
      exact fun i _ ↦ (hVJ (t i)).1
    exact hα (J.lower hdiff_sub hfin_mem)
  · rw [idealChi_def]
    split_ifs
    rw [card_eq_continuum_of_polishGroup hnd]
    have hbc : Cardinal.lift.{u} Cardinal.boundingNumber ≤ Cardinal.continuum.{u} := by
      simpa only [Cardinal.lift_continuum] using
        Cardinal.lift_le.{u}.mpr Cardinal.boundingNumber_le_continuum
    exact hbc.trans (Order.le_succ _)

end JRemoteUltrafilters

/-! ### 3. Proof of Theorem 1.7 -/

section MainTheorem

open scoped PaperLib.UltrafilterSemigroup

private lemma isClosed_and_isDiscrete_of_forall_inter_finite {X : Type*} [TopologicalSpace X]
    [T1Space X] {O : ℕ → Set X} (hO_open : ∀ i, IsOpen (O i)) (hO_cov : (⋃ i, O i) = Set.univ)
    {E : Set X} (hfin : ∀ i, (E ∩ O i).Finite) :
    IsClosed E ∧ IsDiscrete E := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hO_cov y
    refine ⟨O i \ (E ∩ O i), fun z hz ↦ fun hzE ↦ hz.2 ⟨hzE, hz.1⟩,
      (hO_open i).sdiff (hfin i).isClosed, hi, fun h ↦ hy h.1⟩
  · refine ⟨discreteTopology_iff_forall_isOpen.mpr fun U ↦ ?_⟩
    rw [isOpen_induced_iff]
    refine ⟨⋃ x ∈ U, (O (Set.iUnion_eq_univ_iff.mp hO_cov x.1).choose \
        ((E ∩ O (Set.iUnion_eq_univ_iff.mp hO_cov x.1).choose) \ {x.1})), ?_, ?_⟩
    · refine isOpen_biUnion fun x _ ↦ ?_
      let i := (Set.iUnion_eq_univ_iff.mp hO_cov x.1).choose
      exact (hO_open i).sdiff ((hfin i).sdiff.isClosed)
    · ext ⟨y, hyE⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨x, hxE⟩, hxU, hyO, hy_not⟩
        have hyx : y = x := by
          by_contra hne
          exact hy_not ⟨⟨hyE, hyO⟩, hne⟩
        subst hyx
        exact hxU
      · intro hyU
        refine ⟨⟨y, hyE⟩, hyU, (Set.iUnion_eq_univ_iff.mp hO_cov y).choose_spec, ?_⟩
        rintro ⟨_, hne⟩
        exact hne rfl

private lemma preimage_notMem_of_mem_jRemoteUltrafilters {X : Type*} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} {Y : Set X} {u : Ultrafilter Y}
    (hu : u ∈ jRemoteUltrafilters J Y) {A : Set X} (hA : A ∈ J) :
    (Subtype.val : Y → X) ⁻¹' A ∉ u := by
  intro hmem
  obtain ⟨U, hUu, hdisj⟩ := mem_jRemoteUltrafilters_iff.mp hu A hA
  obtain ⟨z, hzU, hzA⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hUu hmem)
  exact Set.disjoint_left.mp hdisj (subset_closure ⟨z, hzU, rfl⟩) hzA

private lemma mem_remainderSet_of_mem_jRemoteUltrafilters {X : Type*} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} (hJ_exh : IsExhaustive J) {Y : Set X} {u : Ultrafilter Y}
    (hu : u ∈ jRemoteUltrafilters J Y) :
    u ∈ Ultrafilter.remainderSet Y := by
  rw [Ultrafilter.mem_remainderSet_iff]
  rintro y rfl
  obtain ⟨O, hOJ, _, hcov⟩ := isExhaustive_iff.mp hJ_exh
  obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hcov y.1
  exact preimage_notMem_of_mem_jRemoteUltrafilters hu (hOJ i).1 (Ultrafilter.mem_pure.mpr hi)

@[to_additive]
private lemma finSuccProd_mem_sdiff_of_last_mem {G : Type*} [Group G] {S : Subsemigroup G}
    {A : Set G} (hL : ∀ s ∈ S, ∀ y ∈ (S : Set G) \ A, s * y ∈ (S : Set G) \ A) :
    ∀ {r : ℕ} (f : Fin (r + 1) → S),
      ((f (Fin.last r) : G) ∈ (S : Set G) \ A) →
        ((finSuccProd f : S) : G) ∈ (S : Set G) \ A
  | 0, f, hlast => by
    simpa [finSuccProd_zero] using hlast
  | r + 1, f, hlast => by
    rw [finSuccProd_succ, MulMemClass.coe_mul]
    have hlast' : ((f (Fin.last r).succ : G) ∈ (S : Set G) \ A) := by
      simpa [Fin.succ_last] using hlast
    exact hL (f 0).1 (f 0).2 _ (finSuccProd_mem_sdiff_of_last_mem hL (fun j ↦ f j.succ) hlast')

@[to_additive]
private def mulBetaStar {S : Type*} [Mul S] (p : Ultrafilter S) (A : Set S) : Set S :=
  {x ∈ A | {y : S | x * y ∈ A} ∈ p}

@[to_additive]
private lemma mem_mulBetaStar_iff {S : Type*} [Mul S] {p : Ultrafilter S} {A : Set S} {x : S} :
    x ∈ mulBetaStar p A ↔ x ∈ A ∧ {y : S | x * y ∈ A} ∈ p :=
  Iff.rfl

private lemma addBetaStar_mem {S : Type*} [Add S] {p : Ultrafilter S} {A : Set S}
    (hp : p + p = p) (hA : A ∈ p) : addBetaStar p A ∈ p := by
  let q := Ultrafilter.multiplicativeHomeomorph S p
  have hq : q * q = q := by
    dsimp only [q]
    rw [← Ultrafilter.multiplicativeHomeomorph_map_add, hp]
  have hAq : Multiplicative.toAdd ⁻¹' A ∈ q := by
    dsimp only [q]
    rw [Ultrafilter.multiplicativeHomeomorph_apply, Ultrafilter.mem_map]
    exact hA
  have hbeta := Ultrafilter.betaStar_mem_of_isIdempotentElem hq hAq
  dsimp only [q] at hbeta
  rw [Ultrafilter.multiplicativeHomeomorph_apply, Ultrafilter.mem_map] at hbeta
  refine Filter.mem_of_superset hbeta fun x hx ↦ ?_
  rcases (@Ultrafilter.mem_betaStar_iff (Multiplicative S) _ q _ (Multiplicative.ofAdd x)).mp hx
    with ⟨hxA, hxy⟩
  dsimp only [q] at hxy
  rw [Ultrafilter.multiplicativeHomeomorph_apply, Ultrafilter.mem_map] at hxy
  exact ⟨hxA, hxy⟩

@[to_additive existing]
private lemma mulBetaStar_mem {S : Type*} [Mul S] {p : Ultrafilter S} {A : Set S}
    (hp : p * p = p) (hA : A ∈ p) : mulBetaStar p A ∈ p := by
  simpa only [mulBetaStar, ← Ultrafilter.betaStar_def] using
    Ultrafilter.betaStar_mem_of_isIdempotentElem hp hA

@[to_additive exists_seq_in_idempotent_jRemote_add]
private lemma exists_seq_in_idempotent_jRemote {G : Type*} [Group G] [TopologicalSpace G]
    [T1Space G] {J : Order.Ideal (Set G)} {S : Subsemigroup G}
    {O : ℕ → Set G} (hOJ : ∀ i, O i ∈ J ∧ IsOpen (O i)) (hO_mono : Monotone O)
    (hO_cov : (⋃ i, O i) = Set.univ) {u : Ultrafilter S}
    (hu_rem : u ∈ jRemoteUltrafilters J S) (hu_idem : u * u = u)
    {D : Set S} (hDu : D ∈ u) :
    ∃ a : ℕ → G,
      Function.Injective a ∧
      IsClosed (Set.range a) ∧ IsDiscrete (Set.range a) ∧
      finiteProducts a ⊆ (Subtype.val : S → G) '' D ∧
      ((∀ i, ∀ s ∈ S, ∀ y ∈ (S : Set G) \ O i, s * y ∈ (S : Set G) \ O i) →
        IsClosed (finiteProducts a) ∧ IsDiscrete (finiteProducts a)) := by
  classical
  have hExh : IsExhaustive J := isExhaustive_iff.mpr ⟨O, hOJ, hO_mono, hO_cov⟩
  have hu_remSet : u ∈ Ultrafilter.remainderSet S :=
    mem_remainderSet_of_mem_jRemoteUltrafilters hExh hu_rem
  let StepData : Type _ := ℕ × Finset S × {V : Set S // V ∈ u}
  have hVn_mem : ∀ st : StepData,
      st.2.2.1 ∩ (Subtype.val : S → G) ⁻¹' (O st.1)ᶜ ∩ (st.2.1 : Set S)ᶜ ∈ u := fun st ↦ by
    have hO_compl : (Subtype.val : S → G) ⁻¹' (O st.1)ᶜ ∈ u :=
      Ultrafilter.compl_mem_iff_notMem.mpr
        (preimage_notMem_of_mem_jRemoteUltrafilters hu_rem (hOJ st.1).1)
    have hfin_compl : ((st.2.1 : Set S)ᶜ) ∈ u :=
      Ultrafilter.compl_mem_iff_notMem.mpr
        (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hu_remSet _ st.2.1.finite_toSet)
    exact Filter.inter_mem (Filter.inter_mem st.2.2.2 hO_compl) hfin_compl
  have hbeta : ∀ st : StepData,
      (mulBetaStar u
        (st.2.2.1 ∩ (Subtype.val : S → G) ⁻¹' (O st.1)ᶜ ∩ (st.2.1 : Set S)ᶜ)).Nonempty :=
    fun st ↦ Ultrafilter.nonempty_of_mem (mulBetaStar_mem hu_idem (hVn_mem st))
  let pick : StepData → S := fun st ↦ (hbeta st).some
  let step : StepData → StepData := fun st ↦
    let W := st.2.2.1 ∩ (Subtype.val : S → G) ⁻¹' (O st.1)ᶜ ∩ (st.2.1 : Set S)ᶜ
    have hpickW : pick st ∈ mulBetaStar u W := (hbeta st).some_mem
    (st.1 + 1, insert (pick st) st.2.1,
      ⟨W ∩ {t : S | pick st * t ∈ W},
        Filter.inter_mem (hVn_mem st) (mem_mulBetaStar_iff.mp hpickW).2⟩)
  let seq : ℕ → StepData := Nat.rec (0, ∅, ⟨D, hDu⟩) (fun _ st ↦ step st)
  have hseq_idx : ∀ n, (seq n).1 = n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + 1) ih
  let x : ℕ → S := fun n ↦ pick (seq n)
  have hx_spec : ∀ n,
      x n ∈ (seq n).2.2.1 ∩ (Subtype.val : S → G) ⁻¹' (O n)ᶜ ∩ ((seq n).2.1 : Set S)ᶜ := by
    intro n
    have hmem :
        x n ∈ (seq n).2.2.1 ∩ (Subtype.val : S → G) ⁻¹' (O (seq n).1)ᶜ ∩ ((seq n).2.1 : Set S)ᶜ :=
      (mem_mulBetaStar_iff.mp (hbeta (seq n)).some_mem).1
    rwa [hseq_idx n] at hmem
  have hx_not_O : ∀ n, (x n : G) ∉ O n := fun n ↦ (hx_spec n).1.2
  have hx_not_seen : ∀ n, x n ∉ (seq n).2.1 := fun n ↦ (hx_spec n).2
  have hseen_mono : Monotone (fun n ↦ (seq n).2.1) := monotone_nat_of_le_succ fun n ↦ by
    change (seq n).2.1 ⊆ insert (x n) (seq n).2.1
    exact Finset.subset_insert _ _
  have hx_mem_seen : ∀ {i n : ℕ}, i < n → x i ∈ (seq n).2.1 := fun {i n} hin ↦
    hseen_mono (Nat.succ_le_of_lt hin) (Finset.mem_insert_self (x i) (seq i).2.1)
  have hx_inj : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hx_not_seen j (hij ▸ hx_mem_seen hlt))
    · rfl
    · exact False.elim (hx_not_seen i (hij.symm ▸ hx_mem_seen hgt))
  let a : ℕ → G := fun n ↦ (x n : G)
  have ha_inj : Function.Injective a := Subtype.val_injective.comp hx_inj
  have hU_anti : Antitone (fun n ↦ (seq n).2.2.1) := antitone_nat_of_succ_le fun n ↦ by
    let W := (seq n).2.2.1 ∩ (Subtype.val : S → G) ⁻¹' (O (seq n).1)ᶜ ∩ ((seq n).2.1 : Set S)ᶜ
    change W ∩ {t : S | x n * t ∈ W} ⊆ (seq n).2.2.1
    exact Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left)
  let sx : Stream' S := x
  have hfp_mem : ∀ (b : Stream' S) (m : S), Hindman.FP b m →
      ∀ n, b = Stream'.drop n sx → m ∈ (seq n).2.2.1 := by
    intro b m hbm
    induction hbm with
    | head b =>
      rintro n rfl
      have hhead : (Stream'.drop n sx).head = x n := Stream'.head_drop sx n
      rw [hhead]
      exact (hx_spec n).1.1
    | of_tail b m _ ih =>
      rintro n rfl
      rw [Stream'.tail_drop'] at ih
      exact hU_anti (Nat.le_succ n) (ih (n + 1) rfl)
    | cons b m _ ih =>
      rintro n rfl
      rw [Stream'.tail_drop'] at ih
      have hm' := ih (n + 1) rfl
      let W := (seq n).2.2.1 ∩ (Subtype.val : S → G) ⁻¹' (O (seq n).1)ᶜ ∩ ((seq n).2.1 : Set S)ᶜ
      change m ∈ W ∩ {t : S | x n * t ∈ W} at hm'
      have hhead : (Stream'.drop n sx).head = x n := Stream'.head_drop sx n
      rw [hhead]
      exact hm'.2.1.1
  have hcoe_prod : ∀ {r : ℕ} (f : Fin (r + 1) → S),
      ((finSuccProd f : S) : G) = finSuccProd (fun j ↦ (f j : G)) := by
    intro r
    induction r with
    | zero => intro f; rfl
    | succ r ih =>
      intro f
      rw [finSuccProd_succ, finSuccProd_succ, MulMemClass.coe_mul, ih]
  have hfp_sub : finiteProducts a ⊆ (Subtype.val : S → G) '' D := by
    intro m hm
    obtain ⟨r, idx, hidx, rfl⟩ := mem_finiteProducts_iff_exists_strictMono.mp hm
    refine ⟨finSuccProd (fun j ↦ x (idx j)), ?_, hcoe_prod _⟩
    have hm_fp : finSuccProd (fun j ↦ x (idx j)) ∈ finiteProducts x :=
      mem_finiteProducts_iff_exists_strictMono.mpr ⟨r, idx, hidx, rfl⟩
    exact hfp_mem sx _ hm_fp 0 rfl
  have hrange_fin : ∀ i, (Set.range a ∩ O i).Finite := fun i ↦ by
    refine ((Finset.range i).finite_toSet.image a).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnO⟩
    refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hge
    exact hx_not_O n (hO_mono (Nat.le_of_not_lt hge) hnO)
  have hrange_cd := isClosed_and_isDiscrete_of_forall_inter_finite
    (fun i ↦ (hOJ i).2) hO_cov hrange_fin
  refine ⟨a, ha_inj, hrange_cd.1, hrange_cd.2, hfp_sub, fun hL ↦ ?_⟩
  refine isClosed_and_isDiscrete_of_forall_inter_finite (fun i ↦ (hOJ i).2) hO_cov fun i ↦ ?_
  let BoundIdx := Σ r : Fin i, Fin (r.1 + 1) → Fin i
  let evalBound : BoundIdx → G := fun p ↦ finSuccProd (fun j ↦ a (p.2 j).1)
  refine (Set.finite_range evalBound).subset ?_
  rintro m ⟨hm_fp, hmO⟩
  obtain ⟨r, idx, hidx, rfl⟩ := mem_finiteProducts_iff_exists_strictMono.mp hm_fp
  let lastIdx : ℕ := idx (Fin.last r)
  have hlast_sdiff : (x lastIdx : G) ∈ (S : Set G) \ O lastIdx := ⟨(x lastIdx).2, hx_not_O lastIdx⟩
  have hprod_sdiff : finSuccProd (fun j ↦ a (idx j)) ∈ (S : Set G) \ O lastIdx := by
    rw [← hcoe_prod (fun j ↦ x (idx j))]
    exact finSuccProd_mem_sdiff_of_last_mem (hL lastIdx) (fun j ↦ x (idx j)) hlast_sdiff
  have hlt_i : lastIdx < i := by
    by_contra hge
    exact hprod_sdiff.2 (hO_mono (Nat.le_of_not_lt hge) hmO)
  have hbound_all : ∀ j : Fin (r + 1), idx j < i := fun j ↦
    (hidx.monotone (Fin.le_last j)).trans_lt hlt_i
  have hr_lt_i : r < i := by
    have hmono_le : ∀ k : Fin (r + 1), k.1 ≤ idx k :=
      Fin.induction (Nat.zero_le _)
        (fun k ih ↦ Nat.succ_le_of_lt (ih.trans_lt (hidx k.castSucc_lt_succ)))
    exact (hmono_le (Fin.last r)).trans_lt hlt_i
  exact ⟨⟨⟨r, hr_lt_i⟩, fun j ↦ ⟨idx j, hbound_all j⟩⟩, rfl⟩

/-- **Main Partition Theorem**: for any left-invariant exhaustive ideal `J` on a `T₁` left
topological group `G`, any `C ∈ J`, and any subsemigroup `S` of `G` that is not `J`-compact in `G`
and satisfies `#S < idealChi J`, there exists an open set `P ⊇ C` (satisfying `P ∉ J` whenever `J`
is not near-maximal) such that every finite coloring of `S \ P` admits a family `𝒜` of closed
discrete injective sequences in `S \ P` with monochromatic pairwise disjoint finite-product sets
whose union lies outside `J` (and with each `finiteProducts a` closed and discrete whenever `J` is
nicely exhaustive with respect to `S`). -/
@[to_additive exists_open_avoiding_monochromatic_finiteSums
  /-- **Main Partition Theorem (additive form)**: for any additively left-invariant exhaustive
  ideal `J` on a `T₁` left topological additive group `G`, any `C ∈ J`, and any additive
  subsemigroup `S` of `G` that is not `J`-compact in `G` and satisfies `#S < idealChi J`, there
  exists an open set `P ⊇ C` (satisfying `P ∉ J` whenever `J` is not near-maximal) such that every
  finite coloring of `S \ P` admits a family `𝒜` of closed discrete injective sequences in `S \ P`
  with monochromatic pairwise disjoint finite-sum sets whose union lies outside `J` (and with each
  `finiteSums a` closed and discrete whenever `J` is nicely exhaustive with respect to `S`). -/]
theorem exists_open_avoiding_monochromatic_finiteProducts {G : Type u} [Group G]
    [TopologicalSpace G] [T1Space G] [ContinuousConstSMul G G] {J : Order.Ideal (Set G)}
    (hJ_inv : IsLeftInvariant J) (hJ_exh : IsExhaustive J) {C : Set G} (hC : C ∈ J)
    {S : Subsemigroup G} (hS_comp : ¬ IsJCompact J (S : Set G)) (hS_card : #S < idealChi J) :
    ∃ P : Set G, IsOpen P ∧ C ⊆ P ∧ (¬ IsNearMaximal J → P ∉ J) ∧
      ∀ {α : Type*} [Finite α] (c : ↑((S : Set G) \ P) → α),
        ∃ 𝒜 : Set (ℕ → G),
          (∀ a ∈ 𝒜, Function.Injective a ∧ Set.range a ⊆ (S : Set G) \ P ∧
            IsClosed (Set.range a) ∧ IsDiscrete (Set.range a)) ∧
          (∃ (hsub : ∀ a ∈ 𝒜, finiteProducts a ⊆ (S : Set G) \ P) (col : α),
            ∀ a (ha : a ∈ 𝒜) x (hx : x ∈ finiteProducts a),
              c ⟨x, hsub a ha hx⟩ = col) ∧
          𝒜.PairwiseDisjoint finiteProducts ∧
          (⋃ a ∈ 𝒜, finiteProducts a) ∉ J ∧
          (IsNicelyExhaustive J S →
            ∀ a ∈ 𝒜, IsClosed (finiteProducts a) ∧ IsDiscrete (finiteProducts a)) := by
  classical
  have hJ_pre : IsPreimageStable J := isPreimageStable_iff_isLeftInvariant.mpr hJ_inv
  obtain ⟨u, hu_rem, hu_idem⟩ := exists_idempotent_mem_jRemoteUltrafilters
    isClosedMap_mul_left_of_continuousConstSMul hJ_pre hS_comp hS_card
  obtain ⟨U₀, hU₀_u, hU₀_disj⟩ := mem_jRemoteUltrafilters_iff.mp hu_rem C hC
  have hU_choice : ∃ U ∈ u, U ⊆ U₀ ∧
      (¬ IsNearMaximal J → (closure ((Subtype.val : S → G) '' U))ᶜ ∉ J) := by
    by_cases hNM : IsNearMaximal J
    · exact ⟨U₀, hU₀_u, Subset.rfl, fun h ↦ False.elim (h hNM)⟩
    · have hnot : ¬ ∀ V ∈ Ultrafilter.map (Subtype.val : S → G) u, (closure V)ᶜ ∈ J :=
        fun h ↦ hNM (isNearMaximal_iff.mpr ⟨Ultrafilter.map Subtype.val u, h⟩)
      push Not at hnot
      obtain ⟨V₀, hV₀_u, hV₀_notJ⟩ := hnot
      let U := U₀ ∩ (Subtype.val : S → G) ⁻¹' V₀
      refine ⟨U, Filter.inter_mem hU₀_u hV₀_u, Set.inter_subset_left, fun _ hmemJ ↦ hV₀_notJ ?_⟩
      have hcl_sub : closure ((Subtype.val : S → G) '' U) ⊆ closure V₀ :=
        closure_mono ((Set.image_mono Set.inter_subset_right).trans
          (Set.image_preimage_subset Subtype.val V₀))
      exact J.lower (Set.compl_subset_compl.mpr hcl_sub) hmemJ
  obtain ⟨U, hU_u, hUU₀, hU_notJ⟩ := hU_choice
  let P : Set G := (closure ((Subtype.val : S → G) '' U))ᶜ
  have hP_open : IsOpen P := isClosed_closure.isOpen_compl
  have hCP : C ⊆ P := by
    have hcl_sub : closure ((Subtype.val : S → G) '' U) ⊆ closure ((Subtype.val : S → G) '' U₀) :=
      closure_mono (Set.image_mono hUU₀)
    exact hU₀_disj.subset_compl_left.trans (Set.compl_subset_compl.mpr hcl_sub)
  have hU_sub_SP : (Subtype.val : S → G) '' U ⊆ (S : Set G) \ P := by
    rintro _ ⟨s, hsU, rfl⟩
    exact ⟨s.2, not_not.mpr (subset_closure ⟨s, hsU, rfl⟩)⟩
  refine ⟨P, hP_open, hCP, hU_notJ, fun {α} _ c ↦ ?_⟩
  let fiber : α → Set S := fun col ↦
    {s ∈ U | ∃ hs : (s : G) ∈ (S : Set G) \ P, c ⟨s.1, hs⟩ = col}
  have hcov : U ⊆ ⋃₀ (Set.range fiber) := fun s hsU ↦ by
    have hsSP : (s : G) ∈ (S : Set G) \ P := hU_sub_SP ⟨s, hsU, rfl⟩
    exact Set.mem_sUnion.mpr ⟨fiber (c ⟨s.1, hsSP⟩), ⟨c ⟨s.1, hsSP⟩, rfl⟩, hsU, hsSP, rfl⟩
  obtain ⟨_, ⟨col, rfl⟩, hDu⟩ :=
    (Ultrafilter.finite_sUnion_mem_iff (Set.finite_range fiber)).mp
      (Filter.mem_of_superset hU_u hcov)
  let D : Set S := fiber col
  have hD_sub_SP : (Subtype.val : S → G) '' D ⊆ (S : Set G) \ P :=
    (Set.image_mono fun _ (hs : _ ∈ fiber col) ↦ hs.1).trans hU_sub_SP
  have hD_col : ∀ x (hx : x ∈ (Subtype.val : S → G) '' D),
      c ⟨x, hD_sub_SP hx⟩ = col := by
    rintro _ ⟨s, ⟨_, _, hscol⟩, rfl⟩
    exact hscol
  have hO_choice : ∃ O : ℕ → Set G, (∀ i, O i ∈ J ∧ IsOpen (O i)) ∧ Monotone O ∧
      (⋃ i, O i) = Set.univ ∧
      (IsNicelyExhaustive J S →
        ∀ i, ∀ s ∈ S, ∀ y ∈ (S : Set G) \ O i, s * y ∈ (S : Set G) \ O i) := by
    by_cases hNice : IsNicelyExhaustive J S
    · obtain ⟨O, hOJ, hO_mono, hO_cov, hO_left⟩ := isNicelyExhaustive_iff.mp hNice
      exact ⟨O, hOJ, hO_mono, hO_cov, fun _ i ↦ (hO_left i).2⟩
    · obtain ⟨O, hOJ, hO_mono, hO_cov⟩ := isExhaustive_iff.mp hJ_exh
      exact ⟨O, hOJ, hO_mono, hO_cov, fun h ↦ False.elim (hNice h)⟩
  obtain ⟨O, hOJ, hO_mono, hO_cov, hO_left⟩ := hO_choice
  let GoodSeq : (ℕ → G) → Prop := fun a ↦
    Function.Injective a ∧ IsClosed (Set.range a) ∧ IsDiscrete (Set.range a) ∧
      finiteProducts a ⊆ (Subtype.val : S → G) '' D ∧
      (IsNicelyExhaustive J S → IsClosed (finiteProducts a) ∧ IsDiscrete (finiteProducts a))
  let famSet : Set (Set (ℕ → G)) :=
    {𝒜 | (∀ a ∈ 𝒜, GoodSeq a) ∧ 𝒜.PairwiseDisjoint finiteProducts}
  have hfam_chain : ∀ c ⊆ famSet, IsChain (· ⊆ ·) c → ∃ ub ∈ famSet, ∀ s ∈ c, s ⊆ ub := by
    intro ch hch hchain
    refine ⟨⋃₀ ch, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hsc, has⟩
      exact (hch hsc).1 a has
    · rintro a ⟨s₁, hs₁, ha₁⟩ b ⟨s₂, hs₂, hb₂⟩ hab
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact (hch hs₂).2 (h12 ha₁) hb₂ hab
      · exact (hch hs₁).2 ha₁ (h21 hb₂) hab
  obtain ⟨𝒜, h𝒜_mem, h𝒜_max⟩ := zorn_subset famSet hfam_chain
  have hunion_mem_u : (Subtype.val : S → G) ⁻¹' (⋃ a ∈ 𝒜, finiteProducts a) ∈ u := by
    by_contra hnot_u
    have hcompl_u : ((Subtype.val : S → G) ⁻¹' (⋃ a ∈ 𝒜, finiteProducts a))ᶜ ∈ u :=
      Ultrafilter.compl_mem_iff_notMem.mpr hnot_u
    let D' : Set S := D ∩ ((Subtype.val : S → G) ⁻¹' (⋃ a ∈ 𝒜, finiteProducts a))ᶜ
    have hD'_u : D' ∈ u := Filter.inter_mem hDu hcompl_u
    obtain ⟨a₀, ha₀_inj, ha₀_cl, ha₀_disc, ha₀_fp, ha₀_nice⟩ :=
      exists_seq_in_idempotent_jRemote hOJ hO_mono hO_cov hu_rem hu_idem hD'_u
    have ha₀_disj : Disjoint (finiteProducts a₀) (⋃ a ∈ 𝒜, finiteProducts a) := by
      refine Set.disjoint_left.mpr fun x hx₀ hxU ↦ ?_
      rcases ha₀_fp hx₀ with ⟨s, hsD', rfl⟩
      exact hsD'.2 hxU
    have ha₀_good : GoodSeq a₀ :=
      ⟨ha₀_inj, ha₀_cl, ha₀_disc,
        ha₀_fp.trans (Set.image_mono Set.inter_subset_left),
        fun hN ↦ ha₀_nice (hO_left hN)⟩
    have ha₀_notMem : a₀ ∉ 𝒜 := fun hmem ↦
      Set.disjoint_left.mp ha₀_disj (apply_mem_finiteProducts a₀ 0)
        (Set.mem_biUnion hmem (apply_mem_finiteProducts a₀ 0))
    have hins_mem : insert a₀ 𝒜 ∈ famSet := by
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases Set.mem_insert_iff.mp hb with rfl | hb𝒜
        · exact ha₀_good
        · exact h𝒜_mem.1 b hb𝒜
      · refine h𝒜_mem.2.insert fun b hb _ ↦ ?_
        exact ha₀_disj.mono_right (Set.subset_biUnion_of_mem hb)
    have hle : insert a₀ 𝒜 ⊆ 𝒜 := h𝒜_max hins_mem (Set.subset_insert a₀ 𝒜)
    exact ha₀_notMem (hle (Set.mem_insert a₀ 𝒜))
  have hunion_notJ : (⋃ a ∈ 𝒜, finiteProducts a) ∉ J := fun hJ_mem ↦
    preimage_notMem_of_mem_jRemoteUltrafilters hu_rem hJ_mem hunion_mem_u
  have hsub_SP : ∀ a ∈ 𝒜, finiteProducts a ⊆ (S : Set G) \ P :=
    fun a ha ↦ (h𝒜_mem.1 a ha).2.2.2.1.trans hD_sub_SP
  refine ⟨𝒜, ?_, ⟨hsub_SP, col, fun a ha x hx ↦ hD_col x ((h𝒜_mem.1 a ha).2.2.2.1 hx)⟩,
    h𝒜_mem.2, hunion_notJ, fun hN a ha ↦ (h𝒜_mem.1 a ha).2.2.2.2 hN⟩
  intro a ha
  obtain ⟨hinj, hcl, hdisc, hfpD, _⟩ := h𝒜_mem.1 a ha
  exact ⟨hinj, (range_subset_finiteProducts a).trans (hfpD.trans hD_sub_SP), hcl, hdisc⟩

end MainTheorem

/-! ### 4. Intended-Domain Witnesses -/

section Witnesses

open scoped PaperLib.UltrafilterSemigroup

/-- Joint intended-domain witness on `(ℝ, +)` with the bounded-sets ideal and `S = (0, ∞)` (plus
`(ℤ, +)`), simultaneously verifying `hindman_injective_of_isLeftCancelAdd`,
`IsAddPreimageStable`, `IsAddLeftInvariant`, `IsAddNicelyExhaustive`, `¬ IsNearMaximal`,
`¬ IsJCompact`, `exists_minimalAddIdempotentElem_mem_jRemoteUltrafilters`,
`aleph_one_le_idealChi_of_isExhaustive`, `boundingNumber_le_idealChi_of_isTopologicalAddGroup`,
and `exists_open_avoiding_monochromatic_finiteSums`. -/
theorem exists_nontrivial_remoteUltrafilter_witnesses :
    (∃ (a : ℕ → ℤ) (col : Bool), Function.Injective a ∧
        ∀ m ∈ finiteSums a, decide (m ≥ 0) = col) ∧
      ∃ (J : Order.Ideal (Set ℝ)) (_ : J.IsProper) (S : AddSubsemigroup ℝ),
        IsAddPreimageStable J ∧ IsAddLeftInvariant J ∧ IsAddNicelyExhaustive J S ∧
          ¬ IsNearMaximal J ∧ ¬ IsJCompact J (S : Set ℝ) ∧ idealChi J = Order.succ (#ℝ) ∧
          (∃ u ∈ jRemoteUltrafilters J S, AddSemigroup.IsMinimalIdempotentElem u) ∧
          ℵ₁ ≤ idealChi J ∧ Cardinal.boundingNumber ≤ idealChi J ∧
          (∃ P : Set ℝ, IsOpen P ∧ Set.Icc (-1 : ℝ) 1 ⊆ P ∧ P ∉ J ∧
            ∃ 𝒜 : Set (ℕ → ℝ),
              (∀ a ∈ 𝒜, Function.Injective a ∧ IsClosed (finiteSums a) ∧
                IsDiscrete (finiteSums a)) ∧
              (⋃ a ∈ 𝒜, finiteSums a) ∉ J) := by
  refine ⟨hindman_injective_of_isLeftCancelAdd (fun z : ℤ ↦ decide (z ≥ 0)), ?_⟩
  let J : Order.Ideal (Set ℝ) :=
    { carrier := {A : Set ℝ | ∃ m : ℕ, A ⊆ Set.Ioo (-(m : ℝ)) m}
      nonempty' := ⟨∅, 0, Set.empty_subset _⟩
      directed' := by
        rintro A ⟨m₁, h₁⟩ B ⟨m₂, h₂⟩
        refine ⟨Set.Ioo (-(max m₁ m₂ : ℕ)) (max m₁ m₂ : ℕ), ⟨max m₁ m₂, Subset.rfl⟩, ?_, ?_⟩
        · exact h₁.trans (Set.Ioo_subset_Ioo (neg_le_neg (by exact_mod_cast le_max_left m₁ m₂))
            (by exact_mod_cast le_max_left m₁ m₂))
        · exact h₂.trans (Set.Ioo_subset_Ioo (neg_le_neg (by exact_mod_cast le_max_right m₁ m₂))
            (by exact_mod_cast le_max_right m₁ m₂))
      lower' := fun A B hAB ⟨m, hm⟩ ↦ ⟨m, hAB.trans hm⟩ }
  have hJprop : J.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr fun ⟨m, hm⟩ ↦ by
    have hm' := hm (Set.mem_univ (m : ℝ))
    exact lt_irrefl (m : ℝ) hm'.2
  let S : AddSubsemigroup ℝ :=
    { carrier := Set.Ioi (0 : ℝ)
      add_mem' := fun ha hb ↦ add_pos ha hb }
  have hpre : IsAddPreimageStable J := isAddPreimageStable_iff.mpr fun A ⟨m, hm⟩ x ↦ by
    refine ⟨m + Nat.ceil |x| + 1, fun y hy ↦ ?_⟩
    have h1 : |x + y| < m := abs_lt.mpr (hm hy)
    have h2 : |y| = |(x + y) - x| := by ring_nf
    have h3 : |y| ≤ |x + y| + |x| := by rw [h2]; exact abs_sub _ _
    have hx_le : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil _
    have hlt : |y| < (m + Nat.ceil |x| + 1 : ℕ) := by
      push_cast
      linarith
    exact abs_lt.mp hlt
  have hleft : IsAddLeftInvariant J := isAddPreimageStable_iff_isAddLeftInvariant.mp hpre
  have hnice : IsAddNicelyExhaustive J S := isAddNicelyExhaustive_iff.mpr (by
    refine ⟨fun n ↦ Set.Ioo (-(n : ℝ)) n, fun n ↦ ⟨⟨n, Subset.rfl⟩, isOpen_Ioo⟩, ?_, ?_, ?_⟩
    · intro m n hmn
      exact Set.Ioo_subset_Ioo (neg_le_neg (by exact_mod_cast hmn)) (by exact_mod_cast hmn)
    · exact Set.iUnion_eq_univ_iff.mpr fun x ↦
        let ⟨n, hn⟩ := exists_nat_gt |x|
        ⟨n, abs_lt.mp hn⟩
    · intro n
      refine ⟨⟨(n : ℝ) + 1, Set.mem_Ioi.mpr (by positivity), fun h ↦ by linarith [h.2]⟩, ?_⟩
      rintro s hs x ⟨hxS, hxA⟩
      have hs0 : (0 : ℝ) < s := hs
      have hx0 : (0 : ℝ) < x := hxS
      exact ⟨add_pos hs hxS, fun h ↦ hxA ⟨by linarith, by linarith [h.2]⟩⟩)
  have hnotNM : ¬ IsNearMaximal J := by
    rw [isNearMaximal_iff]
    rintro ⟨u, hu⟩
    by_cases hmem : Set.Ici (1 : ℝ) ∈ u
    · obtain ⟨m, hm⟩ := hu _ hmem
      have hpt : -(m : ℝ) - 1 ∈ (closure (Set.Ici (1 : ℝ)))ᶜ := by
        rw [isClosed_Ici.closure_eq]
        change ¬ (1 : ℝ) ≤ -(m : ℝ) - 1
        linarith
      linarith [(hm hpt).1]
    · have hcompl : (Set.Ici (1 : ℝ))ᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr hmem
      obtain ⟨m, hm⟩ := hu _ hcompl
      have hcl : closure ((Set.Ici (1 : ℝ))ᶜ) ⊆ Set.Iic (1 : ℝ) :=
        closure_minimal (fun x hx ↦ le_of_not_ge hx) isClosed_Iic
      have hpt : (m : ℝ) + 2 ∈ (closure ((Set.Ici (1 : ℝ))ᶜ))ᶜ := fun h ↦ by
        have hle : (m : ℝ) + 2 ≤ 1 := hcl h
        linarith
      linarith [(hm hpt).2]
  have hBaseOpen : IsIdealBase J (Set.range fun n : ℕ ↦ Set.Ioo (-(n : ℝ)) n) :=
    isIdealBase_iff.mpr
      ⟨Set.range_subset_iff.mpr fun n ↦ ⟨n, Subset.rfl⟩, fun _ ⟨n, hn⟩ ↦ ⟨_, ⟨n, rfl⟩, hn⟩⟩
  have hS_notJ : (S : Set ℝ) ∉ J := fun ⟨m, hm⟩ ↦ by
    have hpt : (m : ℝ) + 1 ∈ (S : Set ℝ) := Set.mem_Ioi.mpr (by positivity)
    linarith [(hm hpt).2]
  have hnotJC : ¬ IsJCompact J (S : Set ℝ) :=
    not_isJCompact_of_isIdealBase_open_of_notMem hBaseOpen
      (fun _ ⟨_, hn⟩ ↦ hn ▸ isOpen_Ioo) hS_notJ
  have hchi : idealChi J = Order.succ (#ℝ) :=
    idealChi_eq_succ_of_isIdealBase_open hBaseOpen fun _ ⟨_, hn⟩ ↦ hn ▸ isOpen_Ioo
  have hScard : #S < idealChi J := by
    rw [hchi]
    exact (Cardinal.mk_set_le (S : Set ℝ)).trans_lt (Order.lt_succ (#ℝ))
  have hrem := exists_minimalAddIdempotentElem_mem_jRemoteUltrafilters
    isClosedMap_add_left_of_continuousConstVAdd hpre hnotJC hScard
  have hale : ℵ₁ ≤ idealChi J := aleph_one_le_idealChi_of_isExhaustive hnice.isExhaustive
  have hnd : ¬ DiscreteTopology ℝ := fun h ↦ by
    have hne : (𝓝[≠] (0 : ℝ)).NeBot := PerfectSpace.not_isolated 0
    have h0 : ({0} : Set ℝ) ∈ 𝓝 (0 : ℝ) := (isOpen_discrete ({0} : Set ℝ)).mem_nhds rfl
    obtain ⟨x, hx0, hxne⟩ := hne.nonempty_of_mem
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h0) self_mem_nhdsWithin)
    exact hxne hx0
  have hBaseSigma : ∃ ℬ : Set (Set ℝ), IsIdealBase J ℬ ∧ ∀ B ∈ ℬ, IsSigmaCompact B := by
    refine ⟨Set.range fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n, isIdealBase_iff.mpr ?_, ?_⟩
    · refine ⟨Set.range_subset_iff.mpr fun n ↦ ⟨n + 1, ?_⟩, fun _ ⟨n, hn⟩ ↦ ?_⟩
      · exact Set.Icc_subset_Ioo (by push_cast; linarith) (by push_cast; linarith)
      · exact ⟨_, ⟨n, rfl⟩, hn.trans Set.Ioo_subset_Icc_self⟩
    · rintro _ ⟨n, rfl⟩
      exact isCompact_Icc.isSigmaCompact
  have hV : ∃ V : ℕ → Set ℝ, (∀ n, V n ∈ J ∧ IsOpen (V n)) ∧ (⋃ n, V n) = Set.univ ∧
      ∀ K, IsCompact K → ∃ n, K ⊆ V n := by
    refine ⟨fun n ↦ Set.Ioo (-(n : ℝ)) n, fun n ↦ ⟨⟨n, Subset.rfl⟩, isOpen_Ioo⟩, ?_, ?_⟩
    · exact Set.iUnion_eq_univ_iff.mpr fun x ↦
        let ⟨n, hn⟩ := exists_nat_gt |x|
        ⟨n, abs_lt.mp hn⟩
    · intro K hK
      obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℝ)
      obtain ⟨n, hn⟩ := exists_nat_gt r
      refine ⟨n, hr.trans fun x hx ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact abs_lt.mp (hx.trans hn)
  have hbnd : Cardinal.boundingNumber ≤ idealChi J := by
    simpa only [Cardinal.lift_id] using
      boundingNumber_le_idealChi_of_isTopologicalAddGroup hnd J hBaseSigma hV
  have hC_mem : Set.Icc (-1 : ℝ) 1 ∈ J :=
    ⟨2, Set.Icc_subset_Ioo (by norm_num) (by norm_num)⟩
  obtain ⟨P, hP_open, hCP, hP_notJ, hPart⟩ := exists_open_avoiding_monochromatic_finiteSums
    hleft hnice.isExhaustive hC_mem hnotJC hScard
  obtain ⟨𝒜, h𝒜_seq, _, _, h𝒜_notJ, h𝒜_nice⟩ :=
    hPart (fun x ↦ decide ((x : ℝ) < 10))
  refine ⟨J, hJprop, S, hpre, hleft, hnice, hnotNM, hnotJC, hchi, hrem, hale, hbnd,
    P, hP_open, hCP, hP_notJ hnotNM, 𝒜,
    fun a ha ↦ ⟨(h𝒜_seq a ha).1, (h𝒜_nice hnice a ha).1, (h𝒜_nice hnice a ha).2⟩, h𝒜_notJ⟩

end Witnesses

end Papers.arxiv_2608_31088
