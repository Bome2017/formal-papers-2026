module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chitayat, Daniel Daigle, Andriy
   Regeta, "Locally finite sets of derivations", arXiv:2606.08677,
   https://arxiv.org/abs/2606.08677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.LocallyFinite
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Locally Finite Sets of Derivations

This file formalizes the core algebraic theory of locally finite and weakly locally finite sets of
derivations of an arbitrary (non-unital, non-associative) algebra $B$ over a field $k$:
derivation-finiteness, basic remarks on locally finite and weakly locally finite Lie subalgebras of
$\mathrm{Der}_k(B)$, preservation of local finiteness under the adjoint representation
$\mathrm{ad}$, the bracket insertion lemma for weakly locally finite sets of derivations, chain
unions, the main theorem on iterated bracket sets, and its three algebraic corollaries on derived
series, solvable Lie subalgebras, and extensions by locally finite derivations.

## Main declarations

- `LocallyFiniteDerivation.IsLocallyFiniteDerSet`,
  `LocallyFiniteDerivation.IsWeaklyLocallyFiniteDerSet`, `LocallyFiniteDerivation.lfd`,
  `LocallyFiniteDerivation.IsDerivationFinite`: locally finite sets of derivations, weakly locally
  finite sets of derivations, the set of locally finite derivations, and derivation-finite
  algebras.
- `LocallyFiniteDerivation.IsLocallyFiniteDerSet.span`,
  `LocallyFiniteDerivation.IsWeaklyLocallyFiniteDerSet.span`,
  `LocallyFiniteDerivation.IsLocallyFiniteDerSet.lieSpan`,
  `LocallyFiniteDerivation.IsWeaklyLocallyFiniteDerSet.lieSpan`:
  invariance under linear spans and generated Lie subalgebras.
- `LocallyFiniteDerivation.finiteDimensional_of_isLocallyFiniteDerSet`,
  `LocallyFiniteDerivation.isLocallyFiniteDerSet_lieSpan_of_finite`,
  `LocallyFiniteDerivation.exists_monotone_locallyFinite_filtration`:
  finite-dimensionality of locally finite Lie subalgebras, local finiteness of finitely generated
  subalgebras of weakly locally finite Lie subalgebras, and countable locally finite filtrations.
- `LocallyFiniteDerivation.isLocallyFiniteSet_ad`,
  `LocallyFiniteDerivation.isWeaklyLocallyFiniteSet_ad`:
  preservation of local finiteness and weak local finiteness under $\mathrm{ad}$.
- `LocallyFiniteDerivation.isWeaklyLocallyFiniteDerSet_insert`:
  adjoining a locally finite derivation $D$ satisfying $[D, \Delta] \subseteq \Delta$ to a weakly
  locally finite set $\Delta$.
- `LocallyFiniteDerivation.isWeaklyLocallyFiniteDerSet_sUnion_of_isChain`:
  chain unions of weakly locally finite sets of derivations.
- `LocallyFiniteDerivation.bracketSeq`, `LocallyFiniteDerivation.bracketSeq_antitone`,
  `LocallyFiniteDerivation.bracketSeq_closed_under_lie`,
  `LocallyFiniteDerivation.main_theorem`:
  iterated bracket sets and the main theorem descending weak local finiteness from $S_n$ to $S$.
- `LocallyFiniteDerivation.corollary_derivedSeries`,
  `LocallyFiniteDerivation.corollary_solvable`,
  `LocallyFiniteDerivation.corollary_solvable_generating_set`,
  `LocallyFiniteDerivation.corollary_extension_by_lfd`:
  corollaries for derived series, solvable Lie subalgebras, bracket-closed generating sets, and
  extensions of weakly locally finite Lie subalgebras by locally finite derivations.

## Source correspondence

- `LocallyFiniteV3.tex`:
  - `\label{0bg93mm5k6gnndrtuiecj8}` (Definition 3.1): `IsLocallyFiniteDerSet`,
    `IsWeaklyLocallyFiniteDerSet`, `lfd`, `IsDerivationFinite`.
  - `\label{03442952-E213-4085-B07A-FABC7408E85A}` (Remark 2.2 on derivations):
    `IsLocallyFiniteDerSet.span`, `IsWeaklyLocallyFiniteDerSet.span`,
    `IsLocallyFiniteDerSet.lieSpan`, `IsWeaklyLocallyFiniteDerSet.lieSpan`.
  - `\label{142CBB6B-6351-448D-8F1A-49C84484D46B}` (Remarks 3.3):
    `finiteDimensional_of_isLocallyFiniteDerSet`,
    `isLocallyFiniteDerSet_lieSpan_of_finite`,
    `exists_monotone_locallyFinite_filtration`.
  - `\label{4979E5BB-25FA-42A9-9B2E-47D08C07D92D}` & `\label{4A1796C5-40AF-4BA4-BFC0-392A69D677C7}`
    (Lemma 3.5): `isLocallyFiniteSet_ad`, `isWeaklyLocallyFiniteSet_ad`.
  - `\label{104779FE-B0E2-4AD0-BB60-6BC97D307EB9}` (Lemma 3.6):
    `isWeaklyLocallyFiniteDerSet_insert`.
  - `\label{DEA84E5E-79BC-4D4B-BF2D-C5735262EA6D}` (Lemma 3.7):
    `isWeaklyLocallyFiniteDerSet_sUnion_of_isChain`.
  - Unnumbered Theorem in Section 1: `bracketSeq`, `bracketSeq_antitone`,
    `bracketSeq_closed_under_lie`, `main_theorem`.
  - `\label{21AFB0A0-0700-4E7F-8AE2-D3557F9656CC}` (Corollary 1): `corollary_derivedSeries`,
    `corollary_solvable`.
  - `\label{CFBD926C-B48D-4238-8595-F09AED548518}` (Corollary 2):
    `corollary_solvable_generating_set`.
  - `\label{CA556DEE-FE7D-4364-A217-A983EBE59700}` (Corollary 3):
    `corollary_extension_by_lfd`.

## Formalization Notes

None.
-/

public section

namespace LocallyFiniteDerivation

/-! ### 1. Definitions and basic closure properties -/

section Definitions

variable {k B : Type*} [CommRing k] [NonUnitalNonAssocRing B] [Module k B]
  [SMulCommClass k B B] [IsScalarTower k B B]

/-- A subset $\Delta \subseteq \mathrm{Der}_k(B)$ is *locally finite* (`IsLocallyFiniteDerSet Δ`)
if its image in $\mathrm{End}_k(B)$ is a locally finite set of linear endomorphisms. -/
def IsLocallyFiniteDerSet (Δ : Set (TauCeti.derivationLieAlgebra k B)) : Prop :=
  Module.End.IsLocallyFiniteSet (Subtype.val '' Δ)

/-- Explicit definitional unfolding of `LocallyFiniteDerivation.IsLocallyFiniteDerSet`. -/
theorem isLocallyFiniteDerSet_def (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    IsLocallyFiniteDerSet Δ ↔ Module.End.IsLocallyFiniteSet (Subtype.val '' Δ) :=
  Iff.rfl

/-- Characterization of `IsLocallyFiniteDerSet` via finitely generated invariant submodules of $B$.
-/
@[grind =]
theorem isLocallyFiniteDerSet_iff {Δ : Set (TauCeti.derivationLieAlgebra k B)} :
    IsLocallyFiniteDerSet Δ ↔
      ∀ x : B, ∃ U : Submodule k B, U.FG ∧ x ∈ U ∧
        ∀ D ∈ Δ, ∀ u ∈ U, (D : Module.End k B) u ∈ U := by
  simp only [IsLocallyFiniteDerSet, Module.End.isLocallyFiniteSet_iff, Set.forall_mem_image]

/-- A subset $\Delta \subseteq \mathrm{Der}_k(B)$ is *weakly locally finite*
(`IsWeaklyLocallyFiniteDerSet Δ`) if its image in $\mathrm{End}_k(B)$ is a weakly locally finite set
of linear endomorphisms. -/
def IsWeaklyLocallyFiniteDerSet (Δ : Set (TauCeti.derivationLieAlgebra k B)) : Prop :=
  Module.End.IsWeaklyLocallyFiniteSet (Subtype.val '' Δ)

/-- Explicit definitional unfolding of `LocallyFiniteDerivation.IsWeaklyLocallyFiniteDerSet`. -/
theorem isWeaklyLocallyFiniteDerSet_def (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    IsWeaklyLocallyFiniteDerSet Δ ↔ Module.End.IsWeaklyLocallyFiniteSet (Subtype.val '' Δ) :=
  Iff.rfl

/-- Characterization of `IsWeaklyLocallyFiniteDerSet` via finite subsets of $\Delta$. -/
@[grind =]
theorem isWeaklyLocallyFiniteDerSet_iff {Δ : Set (TauCeti.derivationLieAlgebra k B)} :
    IsWeaklyLocallyFiniteDerSet Δ ↔
      ∀ S : Set (TauCeti.derivationLieAlgebra k B), S.Finite → S ⊆ Δ →
        IsLocallyFiniteDerSet S := by
  constructor
  · intro h S hSfin hSsub
    exact (Module.End.isWeaklyLocallyFiniteSet_def _).mp h
      (Subtype.val '' S) (hSfin.image _) (Set.image_mono hSsub)
  · intro h
    rw [isWeaklyLocallyFiniteDerSet_def, Module.End.isWeaklyLocallyFiniteSet_def]
    intro T hTfin hTsub
    have hpre : (Subtype.val ⁻¹' T : Set (TauCeti.derivationLieAlgebra k B)).Finite :=
      hTfin.preimage Subtype.val_injective.injOn
    have hpresub : Subtype.val ⁻¹' T ⊆ Δ := by
      intro D hD
      obtain ⟨E, hEΔ, hED⟩ := hTsub hD
      exact (Subtype.val_injective hED) ▸ hEΔ
    have himg : Subtype.val '' (Subtype.val ⁻¹' T : Set (TauCeti.derivationLieAlgebra k B)) =
        T := by
      ext F
      constructor
      · rintro ⟨D, hD, rfl⟩
        exact hD
      · intro hFT
        obtain ⟨D, -, rfl⟩ := hTsub hFT
        exact ⟨D, hFT, rfl⟩
    have hloc := h _ hpre hpresub
    rw [IsLocallyFiniteDerSet, himg] at hloc
    exact hloc

/-- Every subset of a locally finite set of derivations is locally finite. -/
theorem IsLocallyFiniteDerSet.mono {Δ₁ Δ₂ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsLocallyFiniteDerSet Δ₂) (hsub : Δ₁ ⊆ Δ₂) : IsLocallyFiniteDerSet Δ₁ :=
  Module.End.IsLocallyFiniteSet.mono h (Set.image_mono hsub)

/-- Every locally finite set of derivations is weakly locally finite. -/
theorem IsLocallyFiniteDerSet.isWeaklyLocallyFiniteDerSet
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (h : IsLocallyFiniteDerSet Δ) :
    IsWeaklyLocallyFiniteDerSet Δ :=
  Module.End.IsLocallyFiniteSet.isWeaklyLocallyFiniteSet h

/-- The empty set of derivations is locally finite. -/
@[simp]
theorem isLocallyFiniteDerSet_empty :
    IsLocallyFiniteDerSet (∅ : Set (TauCeti.derivationLieAlgebra k B)) := by
  simp [IsLocallyFiniteDerSet]

/-- Every subset of a weakly locally finite set of derivations is weakly locally finite. -/
theorem IsWeaklyLocallyFiniteDerSet.mono {Δ₁ Δ₂ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsWeaklyLocallyFiniteDerSet Δ₂) (hsub : Δ₁ ⊆ Δ₂) : IsWeaklyLocallyFiniteDerSet Δ₁ :=
  Module.End.IsWeaklyLocallyFiniteSet.mono h (Set.image_mono hsub)

/-- The empty set of derivations is weakly locally finite. -/
@[simp]
theorem isWeaklyLocallyFiniteDerSet_empty :
    IsWeaklyLocallyFiniteDerSet (∅ : Set (TauCeti.derivationLieAlgebra k B)) := by
  simp [IsWeaklyLocallyFiniteDerSet]

/-- A finite weakly locally finite set of derivations is locally finite. -/
theorem isLocallyFiniteDerSet_of_finite_of_isWeaklyLocallyFiniteDerSet
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hfin : Δ.Finite)
    (h : IsWeaklyLocallyFiniteDerSet Δ) : IsLocallyFiniteDerSet Δ :=
  isWeaklyLocallyFiniteDerSet_iff.mp h Δ hfin Set.Subset.rfl

variable (k B) in
/-- The set $\mathrm{LFD}_k(B)$ of locally finite $k$-derivations of $B$. -/
def lfd : Set (TauCeti.derivationLieAlgebra k B) :=
  {D | Module.End.IsLocallyFinite (D : Module.End k B)}

/-- Explicit definitional unfolding of `LocallyFiniteDerivation.lfd`. -/
theorem lfd_def :
    lfd k B = {D : TauCeti.derivationLieAlgebra k B |
      Module.End.IsLocallyFinite (D : Module.End k B)} :=
  (rfl)

/-- Membership criterion for `LocallyFiniteDerivation.lfd`. -/
@[simp, grind =]
theorem mem_lfd_iff {D : TauCeti.derivationLieAlgebra k B} :
    D ∈ lfd k B ↔ Module.End.IsLocallyFinite (D : Module.End k B) :=
  (Iff.rfl)

/-- Every weakly locally finite set of derivations consists of locally finite derivations. -/
theorem IsWeaklyLocallyFiniteDerSet.subset_lfd {Δ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsWeaklyLocallyFiniteDerSet Δ) : Δ ⊆ lfd k B :=
  fun _ hD ↦ h.isLocallyFinite_mem (Set.mem_image_of_mem Subtype.val hD)

end Definitions

/-- A $k$-algebra $B$ is *derivation-finite* (`IsDerivationFinite k B`) if there exists a finite
subset $S \subseteq B$ such that every $k$-derivation of $B$ vanishing on $S$ is zero. -/
class IsDerivationFinite (k B : Type*) [CommRing k] [NonUnitalNonAssocRing B] [Module k B]
    [SMulCommClass k B B] [IsScalarTower k B B] : Prop where
  /-- There exists a finite subset $S \subseteq B$ separating $k$-derivations from zero. -/
  exists_finset_eq_zero :
    ∃ S : Finset B, ∀ D : TauCeti.derivationLieAlgebra k B,
      (∀ x ∈ S, (D : Module.End k B) x = 0) → D = 0

section Definitions

variable {k B : Type*} [CommRing k] [NonUnitalNonAssocRing B] [Module k B]
  [SMulCommClass k B B] [IsScalarTower k B B]

/-- Characterization of `IsDerivationFinite` via `Set.Finite`. -/
theorem isDerivationFinite_iff :
    IsDerivationFinite k B ↔
      ∃ S : Set B, S.Finite ∧
        ∀ D : TauCeti.derivationLieAlgebra k B, (∀ x ∈ S, (D : Module.End k B) x = 0) → D = 0 := by
  constructor
  · rintro ⟨⟨S, hS⟩⟩
    exact ⟨(S : Set B), S.finite_toSet, fun D hD ↦ hS D fun x hx ↦ hD x (Finset.mem_coe.mpr hx)⟩
  · rintro ⟨S, hSfin, hS⟩
    exact ⟨⟨hSfin.toFinset, fun D hD ↦ hS D fun x hx ↦ hD x (hSfin.mem_toFinset.mpr hx)⟩⟩

/-- Derivation-finiteness is invariant under multiplicative $k$-linear equivalences. -/
theorem isDerivationFinite_iff_of_linearEquiv {B' : Type*} [NonUnitalNonAssocRing B']
    [Module k B'] [SMulCommClass k B' B'] [IsScalarTower k B' B']
    (e : B ≃ₗ[k] B') (he : ∀ x y : B, e (x * y) = e x * e y) :
    IsDerivationFinite k B ↔ IsDerivationFinite k B' := by
  classical
  constructor
  · rintro ⟨⟨S, hS⟩⟩
    refine ⟨⟨S.image e, fun D hD ↦ ?_⟩⟩
    have hD' : (TauCeti.derivationLieAlgebraCongr e he).symm D = 0 := by
      refine hS _ fun x hx ↦ ?_
      rw [TauCeti.derivationLieAlgebraCongr_symm_apply, hD (e x) (Finset.mem_image_of_mem e hx),
        map_zero]
    have h0 := congrArg (TauCeti.derivationLieAlgebraCongr e he) hD'
    simpa using h0
  · rintro ⟨⟨S, hS⟩⟩
    refine ⟨⟨S.image e.symm, fun D hD ↦ ?_⟩⟩
    have hD' : TauCeti.derivationLieAlgebraCongr e he D = 0 := by
      refine hS _ fun y hy ↦ ?_
      rw [TauCeti.derivationLieAlgebraCongr_apply,
        hD (e.symm y) (Finset.mem_image_of_mem e.symm hy), map_zero]
    have h0 := congrArg (TauCeti.derivationLieAlgebraCongr e he).symm hD'
    simpa using h0

/-! #### Closure under linear span and Lie subalgebra generation -/

private lemma image_span_eq_span_image (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    Subtype.val '' (Submodule.span k Δ : Set (TauCeti.derivationLieAlgebra k B)) =
      (Submodule.span k (Subtype.val '' Δ) : Set (Module.End k B)) := by
  let f : TauCeti.derivationLieAlgebra k B →ₗ[k] Module.End k B :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap := congrArg (fun M : Submodule k (Module.End k B) ↦ (M : Set (Module.End k B)))
    (Submodule.map_span f Δ)
  simpa [f] using hmap

/-- If $\Delta \subseteq \mathrm{Der}_k(B)$ is locally finite, then its $k$-linear span is locally
finite. -/
theorem IsLocallyFiniteDerSet.span {Δ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsLocallyFiniteDerSet Δ) :
    IsLocallyFiniteDerSet (Submodule.span k Δ : Set (TauCeti.derivationLieAlgebra k B)) := by
  rw [IsLocallyFiniteDerSet, image_span_eq_span_image]
  exact Module.End.IsLocallyFiniteSet.span h

/-- If $\Delta \subseteq \mathrm{Der}_k(B)$ is weakly locally finite, then its $k$-linear span is
weakly locally finite. -/
theorem IsWeaklyLocallyFiniteDerSet.span {Δ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsWeaklyLocallyFiniteDerSet Δ) :
    IsWeaklyLocallyFiniteDerSet (Submodule.span k Δ : Set (TauCeti.derivationLieAlgebra k B)) := by
  rw [IsWeaklyLocallyFiniteDerSet, image_span_eq_span_image]
  exact Module.End.IsWeaklyLocallyFiniteSet.span h

section LieSpanBridge

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma image_lieSpan_subset_lieSpan_image (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    Subtype.val '' (LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) Δ :
        Set (TauCeti.derivationLieAlgebra k B)) ⊆
      (LieSubalgebra.lieSpan k (Module.End k B) (Subtype.val '' Δ) : Set (Module.End k B)) := by
  rintro _ ⟨D, hD, rfl⟩
  induction hD using LieSubalgebra.lieSpan_induction with
  | mem E hE => exact LieSubalgebra.subset_lieSpan (Set.mem_image_of_mem Subtype.val hE)
  | zero => exact zero_mem _
  | add E₁ E₂ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
  | smul c E _ ih => exact SMulMemClass.smul_mem c ih
  | lie E₁ E₂ _ _ ih₁ ih₂ =>
    rw [LieSubalgebra.coe_bracket]
    exact LieSubalgebra.lie_mem _ ih₁ ih₂

/-- If $\Delta \subseteq \mathrm{Der}_k(B)$ is locally finite, then the Lie subalgebra it generates
in $\mathrm{Der}_k(B)$ is locally finite. -/
theorem IsLocallyFiniteDerSet.lieSpan {Δ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsLocallyFiniteDerSet Δ) :
    IsLocallyFiniteDerSet
      (LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) Δ :
        Set (TauCeti.derivationLieAlgebra k B)) :=
  Module.End.IsLocallyFiniteSet.mono
    (Module.End.IsLocallyFiniteSet.lieSpan h) (image_lieSpan_subset_lieSpan_image Δ)

/-- If $\Delta \subseteq \mathrm{Der}_k(B)$ is weakly locally finite, then the Lie subalgebra it
generates in $\mathrm{Der}_k(B)$ is weakly locally finite. -/
theorem IsWeaklyLocallyFiniteDerSet.lieSpan {Δ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsWeaklyLocallyFiniteDerSet Δ) :
    IsWeaklyLocallyFiniteDerSet
      (LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) Δ :
        Set (TauCeti.derivationLieAlgebra k B)) :=
  Module.End.IsWeaklyLocallyFiniteSet.mono
    (Module.End.IsWeaklyLocallyFiniteSet.lieSpan h) (image_lieSpan_subset_lieSpan_image Δ)

end LieSpanBridge

end Definitions

/-! ### 2. Remarks on locally finite and weakly locally finite Lie subalgebras -/

section Remarks

variable {k B : Type*} [Field k] [NonUnitalNonAssocRing B] [Module k B]
  [SMulCommClass k B B] [IsScalarTower k B B]

/-- If $B$ is derivation-finite and $L \le \mathrm{Der}_k(B)$ is a locally finite Lie subalgebra,
then $L$ is finite-dimensional over $k$. -/
theorem finiteDimensional_of_isLocallyFiniteDerSet [IsDerivationFinite k B]
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    (hL : IsLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B))) :
    FiniteDimensional k L := by
  obtain ⟨S, hS⟩ := IsDerivationFinite.exists_finset_eq_zero (k := k) (B := B)
  obtain ⟨U, hUFG, hSU, hUinv⟩ :=
    Module.End.IsLocallyFiniteSet.exists_fg_invariant_of_finset hL S
  have hUfin : FiniteDimensional k U := (Submodule.fg_iff_finiteDimensional U).mp hUFG
  let res : L →ₗ[k] Module.End k U :=
    { toFun := fun D ↦
        (D.1 : Module.End k B).restrict fun u hu ↦
          hUinv (D.1 : Module.End k B) (Set.mem_image_of_mem Subtype.val D.2) u hu
      map_add' := fun D₁ D₂ ↦ by
        ext ⟨u, hu⟩
        rfl
      map_smul' := fun c D ↦ by
        ext ⟨u, hu⟩
        rfl }
  have hinj : Function.Injective res := by
    intro D₁ D₂ hEq
    apply Subtype.ext
    rw [← sub_eq_zero]
    refine hS (D₁.1 - D₂.1) fun x hx ↦ ?_
    have hres := congrArg (fun f : Module.End k U ↦ (f ⟨x, hSU (Finset.mem_coe.mpr hx)⟩).1) hEq
    change (D₁.1 : Module.End k B) x = (D₂.1 : Module.End k B) x at hres
    change (D₁.1 : Module.End k B) x - (D₂.1 : Module.End k B) x = 0
    exact sub_eq_zero.mpr hres
  exact FiniteDimensional.of_injective res hinj

/-- If $L \le \mathrm{Der}_k(B)$ is a weakly locally finite Lie subalgebra and $\Delta \subseteq L$
is finite, then the Lie subalgebra generated by $\Delta$ is locally finite. -/
theorem isLocallyFiniteDerSet_lieSpan_of_finite
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    (hL : IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B)))
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hΔfin : Δ.Finite)
    (hΔsub : Δ ⊆ (L : Set (TauCeti.derivationLieAlgebra k B))) :
    IsLocallyFiniteDerSet
      (LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) Δ :
        Set (TauCeti.derivationLieAlgebra k B)) :=
  (isWeaklyLocallyFiniteDerSet_iff.mp hL Δ hΔfin hΔsub).lieSpan

/-- If $B$ is derivation-finite with countable dimension ($\mathrm{rank}_k(B) \le \aleph_0$) and
$L \le \mathrm{Der}_k(B)$ is a weakly locally finite Lie subalgebra, then $L$ is the union of an
increasing sequence of locally finite Lie subalgebras. -/
theorem exists_monotone_locallyFinite_filtration [IsDerivationFinite k B]
    (hB : Module.rank k B ≤ Cardinal.aleph0)
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    (hL : IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B))) :
    ∃ Lseq : ℕ → LieSubalgebra k (TauCeti.derivationLieAlgebra k B),
      Monotone Lseq ∧
        (∀ n, IsLocallyFiniteDerSet (Lseq n : Set (TauCeti.derivationLieAlgebra k B))) ∧
        (⨆ n, Lseq n) = L ∧
        (⋃ n, (Lseq n : Set (TauCeti.derivationLieAlgebra k B))) =
          (L : Set (TauCeti.derivationLieAlgebra k B)) := by
  classical
  obtain ⟨S, hS⟩ := IsDerivationFinite.exists_finset_eq_zero (k := k) (B := B)
  let ev : TauCeti.derivationLieAlgebra k B →ₗ[k] (S → B) :=
    { toFun := fun D s ↦ (D : Module.End k B) s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    intro D₁ D₂ hEq
    rw [← sub_eq_zero]
    refine hS (D₁ - D₂) fun x hx ↦ ?_
    have hx' := congrFun hEq ⟨x, hx⟩
    change (D₁ : Module.End k B) x = (D₂ : Module.End k B) x at hx'
    change (D₁ : Module.End k B) x - (D₂ : Module.End k B) x = 0
    exact sub_eq_zero.mpr hx'
  have hrank_fun : Module.rank k (S → B) ≤ Cardinal.aleph0 := by
    rw [rank_pi, Cardinal.sum_const', Cardinal.mk_fintype]
    have hcard : (Fintype.card S : Cardinal) ≤ Cardinal.aleph0 :=
      (Cardinal.natCast_lt_aleph0).le
    have hmul : (Fintype.card S : Cardinal) * Module.rank k B ≤
        Cardinal.aleph0 * Cardinal.aleph0 := mul_le_mul' hcard hB
    simpa [Cardinal.aleph0_mul_aleph0] using hmul
  have hrank_der : Module.rank k (TauCeti.derivationLieAlgebra k B) ≤ Cardinal.aleph0 := by
    have hle := LinearMap.lift_rank_le_of_injective ev hev_inj
    have hle' : Cardinal.lift (Module.rank k (TauCeti.derivationLieAlgebra k B)) ≤
        Cardinal.lift Cardinal.aleph0 :=
      hle.trans (Cardinal.lift_le.mpr hrank_fun)
    simpa using hle'
  have hrank_L : Module.rank k L ≤ Cardinal.aleph0 :=
    (Submodule.rank_le L.toSubmodule).trans hrank_der
  let b := Module.Basis.ofVectorSpace k L
  have hcount_idx : Countable (Module.Basis.ofVectorSpaceIndex k L) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa [b.mk_eq_rank''] using hrank_L
  by_cases hEmpty : IsEmpty (Module.Basis.ofVectorSpaceIndex k L)
  · have hLbot : L = ⊥ := by
      ext D
      simp only [LieSubalgebra.mem_bot]
      constructor
      · intro hD
        have hzero : (⟨D, hD⟩ : L) = 0 := by
          rw [← b.linearCombination_repr ⟨D, hD⟩, Finsupp.linearCombination_apply, Finsupp.sum]
          exact Finset.sum_eq_zero fun i _ ↦ (hEmpty.false i).elim
        exact congrArg Subtype.val hzero
      · rintro rfl
        exact L.zero_mem
    refine ⟨fun _ ↦ ⊥, monotone_const, fun _ ↦ ?_, by rw [hLbot, iSup_const], by simp [hLbot]⟩
    have hbot : ((⊥ : LieSubalgebra k (TauCeti.derivationLieAlgebra k B)) :
        Set (TauCeti.derivationLieAlgebra k B)) = {0} := by
      ext D
      simp
    rw [hbot, IsLocallyFiniteDerSet, Set.image_singleton]
    exact (Module.End.isLocallyFinite_def 0).mp Module.End.isLocallyFinite_zero
  · have : Nonempty (Module.Basis.ofVectorSpaceIndex k L) := not_isEmpty_iff.mp hEmpty
    obtain ⟨enum, henum⟩ := exists_surjective_nat (Module.Basis.ofVectorSpaceIndex k L)
    let g : ℕ → TauCeti.derivationLieAlgebra k B := fun i ↦ (b (enum i)).1
    have hg_mem : ∀ i, g i ∈ L := fun i ↦ (b (enum i)).2
    let Lseq : ℕ → LieSubalgebra k (TauCeti.derivationLieAlgebra k B) := fun n ↦
      LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B)
        (g '' (Finset.range n : Set ℕ))
    have hmono : Monotone Lseq := by
      intro m n hmn
      exact LieSubalgebra.lieSpan_mono (Set.image_mono (Finset.range_mono hmn))
    have hle : ∀ n, Lseq n ≤ L := by
      intro n
      rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨i, -, rfl⟩
      exact hg_mem i
    have hloc : ∀ n, IsLocallyFiniteDerSet (Lseq n : Set (TauCeti.derivationLieAlgebra k B)) := by
      intro n
      refine isLocallyFiniteDerSet_lieSpan_of_finite L hL ((Finset.range n).finite_toSet.image g) ?_
      rintro _ ⟨i, -, rfl⟩
      exact hg_mem i
    have hmem_union : ∀ D ∈ L, ∃ n, D ∈ Lseq n := by
      intro D hD
      let f := b.repr ⟨D, hD⟩
      choose idx hidx using fun i : f.support ↦ henum i.1
      let N : ℕ := f.support.attach.sup idx + 1
      refine ⟨N, ?_⟩
      have hrepr : (⟨D, hD⟩ : L) = ∑ i ∈ f.support, f i • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr ⟨D, hD⟩).symm
      have hDval : D = ∑ i ∈ f.support, f i • (b i).1 := by
        have := congrArg Subtype.val hrepr
        simpa using this
      rw [hDval]
      refine Submodule.sum_mem (Lseq N).toSubmodule fun i hi ↦ ?_
      refine Submodule.smul_mem (Lseq N).toSubmodule (f i) ?_
      refine LieSubalgebra.subset_lieSpan ⟨idx ⟨i, hi⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_attach f.support ⟨i, hi⟩))
      · simp [g, hidx ⟨i, hi⟩]
    refine ⟨Lseq, hmono, hloc, ?_, ?_⟩
    · refine le_antisymm (iSup_le hle) fun D hD ↦ ?_
      obtain ⟨n, hn⟩ := hmem_union D hD
      exact le_iSup Lseq n hn
    · ext D
      simp only [Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨fun ⟨n, hn⟩ ↦ hle n hn, hmem_union D⟩

end Remarks

/-! ### 3. Adjoint local finiteness, bracket insertion, and chain unions -/

section AdjointAndInsertion

variable {k B : Type*} [Field k] [NonUnitalNonAssocRing B] [Module k B]
  [SMulCommClass k B B] [IsScalarTower k B B]

/-- If $B$ is derivation-finite and $\Delta \subseteq \mathrm{Der}_k(B)$ is locally finite, then
$\mathrm{ad}(\Delta) \subseteq \mathrm{End}_k(\mathrm{Der}_k(B))$ is locally finite. -/
theorem isLocallyFiniteSet_ad [IsDerivationFinite k B]
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hΔ : IsLocallyFiniteDerSet Δ) :
    Module.End.IsLocallyFiniteSet
      ((LieAlgebra.ad k (TauCeti.derivationLieAlgebra k B)) '' Δ) := by
  rw [Module.End.isLocallyFiniteSet_iff]
  intro E
  obtain ⟨S, hS⟩ := IsDerivationFinite.exists_finset_eq_zero (k := k) (B := B)
  obtain ⟨U, hUFG, hSU, hUinv⟩ :=
    Module.End.IsLocallyFiniteSet.exists_fg_invariant_of_finset hΔ S
  have hEUFG : (U.map (E : Module.End k B) ⊔ U).FG := (hUFG.map _).sup hUFG
  obtain ⟨sW, hsW⟩ := hEUFG
  obtain ⟨W, hWFG, hsWW, hWinv⟩ :=
    Module.End.IsLocallyFiniteSet.exists_fg_invariant_of_finset hΔ sW
  have hEUW : U.map (E : Module.End k B) ⊔ U ≤ W := by
    rw [← hsW, Submodule.span_le]
    exact hsWW
  let Xseq : ℕ → Set (TauCeti.derivationLieAlgebra k B) :=
    Nat.rec {E} fun _ prev ↦ {Z | ∃ D ∈ Δ, ∃ F ∈ prev, Z = ⁅D, F⁆}
  have hXseq_maps : ∀ n, ∀ F ∈ Xseq n, ∀ u ∈ U, (F : Module.End k B) u ∈ W := by
    intro n
    induction n with
    | zero =>
      intro F hF u hu
      rcases Set.mem_singleton_iff.mp hF with rfl
      exact hEUW (Submodule.mem_sup_left ⟨u, hu, rfl⟩)
    | succ n ih =>
      rintro Z ⟨D, hD, F, hF, rfl⟩ u hu
      have hbr : ((⁅D, F⁆ : TauCeti.derivationLieAlgebra k B) : Module.End k B) u =
          (D : Module.End k B) ((F : Module.End k B) u) -
            (F : Module.End k B) ((D : Module.End k B) u) := rfl
      rw [hbr]
      refine W.sub_mem ?_ ?_
      · exact hWinv (D : Module.End k B) (Set.mem_image_of_mem Subtype.val hD) _ (ih F hF u hu)
      · exact ih F hF _ (hUinv (D : Module.End k B) (Set.mem_image_of_mem Subtype.val hD) u hu)
  let X : Set (TauCeti.derivationLieAlgebra k B) := ⋃ n : ℕ, Xseq n
  let Xbar : Submodule k (TauCeti.derivationLieAlgebra k B) := Submodule.span k X
  have hXbar_maps : ∀ F ∈ Xbar, ∀ u ∈ U, (F : Module.End k B) u ∈ W := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hF
      exact hXseq_maps n F hn
    | zero =>
      intro u _
      exact W.zero_mem
    | add F₁ F₂ _ _ ih₁ ih₂ =>
      intro u hu
      exact W.add_mem (ih₁ u hu) (ih₂ u hu)
    | smul c F _ ih =>
      intro u hu
      exact W.smul_mem c (ih u hu)
  have hUfin : FiniteDimensional k U := (Submodule.fg_iff_finiteDimensional U).mp hUFG
  have hWfin : FiniteDimensional k W := (Submodule.fg_iff_finiteDimensional W).mp hWFG
  let Φ : Xbar →ₗ[k] (U →ₗ[k] W) :=
    { toFun := fun F ↦
        LinearMap.codRestrict W ((F.1 : Module.End k B).domRestrict U) fun u ↦
          hXbar_maps F.1 F.2 u.1 u.2
      map_add' := fun F₁ F₂ ↦ by
        ext ⟨u, hu⟩
        rfl
      map_smul' := fun c F ↦ by
        ext ⟨u, hu⟩
        rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro F₁ F₂ hEq
    apply Subtype.ext
    rw [← sub_eq_zero]
    refine hS (F₁.1 - F₂.1) fun x hx ↦ ?_
    have hval := congrArg (fun f : U →ₗ[k] W ↦ (f ⟨x, hSU (Finset.mem_coe.mpr hx)⟩).1) hEq
    change (F₁.1 : Module.End k B) x = (F₂.1 : Module.End k B) x at hval
    change (F₁.1 : Module.End k B) x - (F₂.1 : Module.End k B) x = 0
    exact sub_eq_zero.mpr hval
  have hXbar_fin : FiniteDimensional k Xbar := FiniteDimensional.of_injective Φ hΦ_inj
  have hXbar_FG : Xbar.FG := (Submodule.fg_iff_finiteDimensional Xbar).mpr hXbar_fin
  refine ⟨Xbar, hXbar_FG, Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, rfl⟩), ?_⟩
  rintro _ ⟨D, hD, rfl⟩ F hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hF
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨n + 1, ?_⟩)
    exact ⟨D, hD, F, hn, rfl⟩
  | zero =>
    rw [map_zero]
    exact Xbar.zero_mem
  | add F₁ F₂ _ _ ih₁ ih₂ =>
    rw [map_add]
    exact Xbar.add_mem ih₁ ih₂
  | smul c F _ ih =>
    rw [map_smul]
    exact Xbar.smul_mem c ih

/-- If $B$ is derivation-finite and $\Delta \subseteq \mathrm{Der}_k(B)$ is weakly locally finite,
then $\mathrm{ad}(\Delta) \subseteq \mathrm{End}_k(\mathrm{Der}_k(B))$ is weakly locally finite. -/
theorem isWeaklyLocallyFiniteSet_ad [IsDerivationFinite k B]
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hΔ : IsWeaklyLocallyFiniteDerSet Δ) :
    Module.End.IsWeaklyLocallyFiniteSet
      ((LieAlgebra.ad k (TauCeti.derivationLieAlgebra k B)) '' Δ) := by
  rw [Module.End.isWeaklyLocallyFiniteSet_def]
  intro T hTfin hTsub
  choose f hfΔ hfeq using fun t : T ↦ hTsub t.2
  let S : Set (TauCeti.derivationLieAlgebra k B) := Set.range f
  have : Finite T := hTfin.to_subtype
  have hSfin : S.Finite := Set.finite_range f
  have hSsub : S ⊆ Δ := by
    rintro _ ⟨t, rfl⟩
    exact hfΔ t
  have hSloc : IsLocallyFiniteDerSet S := isWeaklyLocallyFiniteDerSet_iff.mp hΔ S hSfin hSsub
  refine (isLocallyFiniteSet_ad hSloc).mono ?_
  intro g hgT
  exact ⟨f ⟨g, hgT⟩, ⟨⟨g, hgT⟩, rfl⟩, hfeq ⟨g, hgT⟩⟩

/-- If $B$ is derivation-finite, $\Delta \subseteq \mathrm{Der}_k(B)$ is weakly locally finite,
and $D \in \mathrm{LFD}_k(B)$ satisfies $[D, E] \in \Delta$ for all $E \in \Delta$, then
$\mathrm{insert}\; D\; \Delta$ is weakly locally finite. -/
theorem isWeaklyLocallyFiniteDerSet_insert [IsDerivationFinite k B]
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hΔ : IsWeaklyLocallyFiniteDerSet Δ)
    {D : TauCeti.derivationLieAlgebra k B} (hD : D ∈ lfd k B)
    (hcomm : ∀ E ∈ Δ, ⁅D, E⁆ ∈ Δ) :
    IsWeaklyLocallyFiniteDerSet (insert D Δ) := by
  have hspan_wlf : IsWeaklyLocallyFiniteDerSet
      (Submodule.span k Δ : Set (TauCeti.derivationLieAlgebra k B)) :=
    hΔ.span
  have hspan_comm : ∀ E ∈ Submodule.span k Δ, ⁅D, E⁆ ∈ Submodule.span k Δ := by
    intro E hE
    induction hE using Submodule.span_induction with
    | mem F hF => exact Submodule.subset_span (hcomm F hF)
    | zero =>
      rw [lie_zero]
      exact Submodule.zero_mem _
    | add F₁ F₂ _ _ ih₁ ih₂ =>
      rw [lie_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c F _ ih =>
      rw [lie_smul]
      exact Submodule.smul_mem _ c ih
  let Δbar : Submodule k (TauCeti.derivationLieAlgebra k B) := Submodule.span k Δ
  suffices hbar : IsWeaklyLocallyFiniteDerSet (insert D (Δbar : Set _)) from
    hbar.mono (Set.insert_subset_insert Submodule.subset_span)
  rw [isWeaklyLocallyFiniteDerSet_iff]
  intro S hSfin hSsub
  let S₀ : Set (TauCeti.derivationLieAlgebra k B) := S ∩ (Δbar : Set _)
  have hS₀fin : S₀.Finite := hSfin.subset Set.inter_subset_left
  have hS₀sub : S₀ ⊆ (Δbar : Set _) := Set.inter_subset_right
  have hadD : Module.End.IsLocallyFiniteSet
      ({LieAlgebra.ad k (TauCeti.derivationLieAlgebra k B) D} :
        Set (Module.End k (TauCeti.derivationLieAlgebra k B))) := by
    have hDloc : IsLocallyFiniteDerSet ({D} : Set (TauCeti.derivationLieAlgebra k B)) := by
      rw [isLocallyFiniteDerSet_def, Set.image_singleton]
      exact (Module.End.isLocallyFinite_def (D : Module.End k B)).mp (mem_lfd_iff.mp hD)
    simpa [Set.image_singleton] using isLocallyFiniteSet_ad hDloc
  obtain ⟨U, hUFG, hS₀U, hUad⟩ :=
    Module.End.IsLocallyFiniteSet.exists_fg_invariant_of_finset hadD hS₀fin.toFinset
  let Δ' : Submodule k (TauCeti.derivationLieAlgebra k B) := U ⊓ Δbar
  have hΔ'FG : Δ'.FG := hUFG.of_le inf_le_left
  have hS₀Δ' : S₀ ⊆ (Δ' : Set _) := by
    intro E hE
    exact ⟨hS₀U (hS₀fin.mem_toFinset.mpr hE), hS₀sub hE⟩
  have hΔ'comm : ∀ E ∈ Δ', ⁅D, E⁆ ∈ Δ' := by
    intro E hE
    exact ⟨hUad (LieAlgebra.ad k (TauCeti.derivationLieAlgebra k B) D) rfl E hE.1,
      hspan_comm E hE.2⟩
  obtain ⟨Bfin, hBfin⟩ := hΔ'FG
  have hBsub : (Bfin : Set (TauCeti.derivationLieAlgebra k B)) ⊆ (Δbar : Set _) := by
    intro E hE
    have hEΔ' : E ∈ Δ' := by
      rw [← hBfin]
      exact Submodule.subset_span hE
    exact hEΔ'.2
  have hBloc : IsLocallyFiniteDerSet (Bfin : Set (TauCeti.derivationLieAlgebra k B)) :=
    isWeaklyLocallyFiniteDerSet_iff.mp hspan_wlf (Bfin : Set _) Bfin.finite_toSet hBsub
  have hΔ'loc : IsLocallyFiniteDerSet (Δ' : Set (TauCeti.derivationLieAlgebra k B)) := by
    rw [← hBfin]
    exact hBloc.span
  have hins : IsLocallyFiniteDerSet (insert D (Δ' : Set (TauCeti.derivationLieAlgebra k B))) := by
    rw [IsLocallyFiniteDerSet, Set.image_insert_eq]
    refine Module.End.IsLocallyFiniteSet.insert_of_sub_comm_mem hΔ'loc (mem_lfd_iff.mp hD) ?_
    rintro _ ⟨E, hEΔ', rfl⟩
    exact ⟨⁅D, E⁆, hΔ'comm E hEΔ', rfl⟩
  refine hins.mono fun E hES ↦ ?_
  rcases Set.mem_insert_iff.mp (hSsub hES) with rfl | hEΔbar
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem D (hS₀Δ' ⟨hES, hEΔbar⟩)

/-- The union of a chain of weakly locally finite sets of derivations is weakly locally finite. -/
theorem isWeaklyLocallyFiniteDerSet_sUnion_of_isChain
    {𝒳 : Set (Set (TauCeti.derivationLieAlgebra k B))}
    (hchain : IsChain (· ⊆ ·) 𝒳)
    (h : ∀ X ∈ 𝒳, IsWeaklyLocallyFiniteDerSet X) :
    IsWeaklyLocallyFiniteDerSet (⋃₀ 𝒳) := by
  rw [IsWeaklyLocallyFiniteDerSet, Set.image_sUnion]
  have hchain' : IsChain (· ⊆ ·) ((fun X ↦ Subtype.val '' X) '' 𝒳) := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne
    have hXY : X ≠ Y := fun hEq ↦ hne (congrArg _ hEq)
    rcases hchain hX hY hXY with hsub | hsub
    · exact Or.inl (Set.image_mono hsub)
    · exact Or.inr (Set.image_mono hsub)
  refine Module.End.isWeaklyLocallyFiniteSet_sUnion_of_isChain hchain' ?_
  rintro _ ⟨X, hX, rfl⟩
  exact h X hX

end AdjointAndInsertion

/-! ### 4. Iterated bracket sequence and the Main Theorem -/

section BracketSeq

variable {L : Type*} [Bracket L L]

/-- The iterated bracket sequence $S_0 = S$, $S_{n+1} = [S_n, S_n]$ of a subset $S$ of a type
with a bracket operation. -/
def bracketSeq (S : Set L) : ℕ → Set L
  | 0 => S
  | n + 1 => {x | ∃ D ∈ bracketSeq S n, ∃ E ∈ bracketSeq S n, x = ⁅D, E⁆}

/-- Unfolding of `bracketSeq` at $0$. -/
@[simp]
theorem bracketSeq_zero (S : Set L) : bracketSeq S 0 = S :=
  (rfl)

/-- Unfolding of `bracketSeq` at $n + 1$. -/
theorem bracketSeq_succ (S : Set L) (n : ℕ) :
    bracketSeq S (n + 1) = {x | ∃ D ∈ bracketSeq S n, ∃ E ∈ bracketSeq S n, x = ⁅D, E⁆} :=
  (rfl)

/-- Membership criterion for `bracketSeq S (n + 1)`. -/
@[simp, grind =]
theorem mem_bracketSeq_succ_iff {S : Set L} {n : ℕ} {x : L} :
    x ∈ bracketSeq S (n + 1) ↔ ∃ D ∈ bracketSeq S n, ∃ E ∈ bracketSeq S n, x = ⁅D, E⁆ :=
  (Iff.rfl)

private lemma bracketSeq_succ_subset {S : Set L} (hS : ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ S) (n : ℕ) :
    bracketSeq S (n + 1) ⊆ bracketSeq S n := by
  induction n with
  | zero =>
    rintro _ ⟨D, hD, E, hE, rfl⟩
    exact hS D hD E hE
  | succ n ih =>
    rintro _ ⟨D, hD, E, hE, rfl⟩
    exact ⟨D, ih hD, E, ih hE, rfl⟩

/-- If $S$ is closed under the bracket, then `bracketSeq S` is antitone. -/
theorem bracketSeq_antitone {S : Set L} (hS : ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ S) :
    Antitone (bracketSeq S) :=
  antitone_nat_of_succ_le (bracketSeq_succ_subset hS)

/-- If $S$ is closed under the bracket, then every `bracketSeq S n` is closed under the bracket. -/
theorem bracketSeq_closed_under_lie {S : Set L} (hS : ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ S) :
    ∀ n D E, D ∈ bracketSeq S n → E ∈ bracketSeq S n → ⁅D, E⁆ ∈ bracketSeq S n :=
  fun n D E hD hE ↦ bracketSeq_succ_subset hS n ⟨D, hD, E, hE, rfl⟩

end BracketSeq

section MainTheorem

variable {k B : Type*} [Field k] [NonUnitalNonAssocRing B] [Module k B]
  [SMulCommClass k B B] [IsScalarTower k B B]

private lemma isWeaklyLocallyFiniteDerSet_bracketSeq_pred [IsDerivationFinite k B]
    {S : Set (TauCeti.derivationLieAlgebra k B)} (hSlfd : S ⊆ lfd k B)
    (hSbr : ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ S) {n : ℕ}
    (hsucc : IsWeaklyLocallyFiniteDerSet (bracketSeq S (n + 1))) :
    IsWeaklyLocallyFiniteDerSet (bracketSeq S n) := by
  let fam : Set (Set (TauCeti.derivationLieAlgebra k B)) :=
    {X | bracketSeq S (n + 1) ⊆ X ∧ X ⊆ bracketSeq S n ∧ IsWeaklyLocallyFiniteDerSet X}
  have hmem0 : bracketSeq S (n + 1) ∈ fam :=
    ⟨Set.Subset.rfl, bracketSeq_antitone hSbr (Nat.le_succ n), hsucc⟩
  obtain ⟨Xstar, -, hXstar_max⟩ :=
    zorn_subset_nonempty fam (fun c hc hchain hne ↦ by
      refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun X hXc ↦ Set.subset_sUnion_of_mem hXc⟩
      · obtain ⟨X₀, hX₀c⟩ := hne
        exact (hc hX₀c).1.trans (Set.subset_sUnion_of_mem hX₀c)
      · exact Set.sUnion_subset fun X hXc ↦ (hc hXc).2.1
      · exact isWeaklyLocallyFiniteDerSet_sUnion_of_isChain hchain fun X hXc ↦ (hc hXc).2.2)
      (bracketSeq S (n + 1)) hmem0
  obtain ⟨hSn1X, hXSn, hXwlf⟩ := hXstar_max.prop
  have hSnX : bracketSeq S n ⊆ Xstar := by
    intro D hD
    have hDlfd : D ∈ lfd k B := hSlfd (bracketSeq_antitone hSbr (Nat.zero_le n) hD)
    have hcomm : ∀ E ∈ Xstar, ⁅D, E⁆ ∈ Xstar :=
      fun E hE ↦ hSn1X ⟨D, hD, E, hXSn hE, rfl⟩
    have hins_mem : insert D Xstar ∈ fam :=
      ⟨hSn1X.trans (Set.subset_insert D Xstar),
        Set.insert_subset hD hXSn,
        isWeaklyLocallyFiniteDerSet_insert hXwlf hDlfd hcomm⟩
    exact hXstar_max.le_of_ge hins_mem (Set.subset_insert D Xstar) (Set.mem_insert D Xstar)
  exact hXwlf.mono hSnX

/-- **Main Theorem**: Let $B$ be a derivation-finite algebra over a field $k$, and let
$S \subseteq \mathrm{LFD}_k(B)$ be a bracket-closed subset. If some term `bracketSeq S n` of the
iterated bracket sequence is weakly locally finite, then $S$ is weakly locally finite. -/
theorem main_theorem [IsDerivationFinite k B]
    {S : Set (TauCeti.derivationLieAlgebra k B)} (hSlfd : S ⊆ lfd k B)
    (hSbr : ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ S)
    (h : ∃ n : ℕ, IsWeaklyLocallyFiniteDerSet (bracketSeq S n)) :
    IsWeaklyLocallyFiniteDerSet S := by
  obtain ⟨n, hn⟩ := h
  induction n with
  | zero => simpa using hn
  | succ n ih => exact ih (isWeaklyLocallyFiniteDerSet_bracketSeq_pred hSlfd hSbr hn)

end MainTheorem

/-! ### 5. Corollaries -/

section Corollaries

variable {k B : Type*} [Field k] [NonUnitalNonAssocRing B] [Module k B]
  [SMulCommClass k B B] [IsScalarTower k B B]

private lemma bracketSeq_subset_derivedSeries
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B)) (n : ℕ) :
    bracketSeq (L : Set (TauCeti.derivationLieAlgebra k B)) n ⊆
      Subtype.val '' (LieAlgebra.derivedSeries k L n : Set L) := by
  induction n with
  | zero =>
    intro D hD
    exact ⟨⟨D, hD⟩, trivial, rfl⟩
  | succ n ih =>
    rintro _ ⟨D, hD, E, hE, rfl⟩
    obtain ⟨d, hd, rfl⟩ := ih hD
    obtain ⟨e, he, rfl⟩ := ih hE
    refine ⟨⁅d, e⁆, ?_, rfl⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie hd he

/-- If $B$ is derivation-finite and $L \le \mathrm{Der}_k(B)$ satisfies
$L \subseteq \mathrm{LFD}_k(B)$ with some term $L^{(n)}$ of its derived series weakly locally
finite, then $L$ is weakly locally finite. -/
theorem corollary_derivedSeries [IsDerivationFinite k B]
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    (hLlfd : (L : Set (TauCeti.derivationLieAlgebra k B)) ⊆ lfd k B)
    (h : ∃ n : ℕ, IsWeaklyLocallyFiniteDerSet
      (Subtype.val '' (LieAlgebra.derivedSeries k L n : Set L))) :
    IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B)) := by
  obtain ⟨n, hn⟩ := h
  refine main_theorem hLlfd (fun D hD E hE ↦ L.lie_mem hD hE) ⟨n, ?_⟩
  exact hn.mono (bracketSeq_subset_derivedSeries L n)

/-- If $B$ is derivation-finite and $L \le \mathrm{Der}_k(B)$ is a solvable Lie subalgebra
consisting of locally finite derivations, then $L$ is weakly locally finite. -/
theorem corollary_solvable [IsDerivationFinite k B]
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    [LieAlgebra.IsSolvable L]
    (hLlfd : (L : Set (TauCeti.derivationLieAlgebra k B)) ⊆ lfd k B) :
    IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B)) := by
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable (R := k) (L := L)
  refine corollary_derivedSeries L hLlfd ⟨n, ?_⟩
  have hsub : Subtype.val '' (LieAlgebra.derivedSeries k L n : Set L) ⊆
      ({0} : Set (TauCeti.derivationLieAlgebra k B)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, hn, LieSubmodule.mem_bot] at hx
    simp [hx]
  have hzero : IsWeaklyLocallyFiniteDerSet ({0} : Set (TauCeti.derivationLieAlgebra k B)) := by
    rw [IsWeaklyLocallyFiniteDerSet, Set.image_singleton,
      Module.End.isWeaklyLocallyFiniteSet_singleton_iff]
    exact Module.End.isLocallyFinite_zero
  exact hzero.mono hsub

/-- If $B$ is derivation-finite and $L \le \mathrm{Der}_k(B)$ is a solvable Lie subalgebra
possessing a bracket-closed generating set contained in $\mathrm{LFD}_k(B)$, then $L$ is weakly
locally finite. -/
theorem corollary_solvable_generating_set [IsDerivationFinite k B]
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    [LieAlgebra.IsSolvable L]
    (hgen : ∃ S : Set (TauCeti.derivationLieAlgebra k B),
      LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) S = L ∧
        S ⊆ lfd k B ∧ ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ S) :
    IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B)) := by
  obtain ⟨S, hspan, hSlfd, hSbr⟩ := hgen
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable (R := k) (L := L)
  have hSL : S ⊆ (L : Set (TauCeti.derivationLieAlgebra k B)) := by
    rw [← hspan]
    exact LieSubalgebra.subset_lieSpan
  have hseq_sub : ∀ m,
      bracketSeq S m ⊆ bracketSeq (L : Set (TauCeti.derivationLieAlgebra k B)) m := by
    intro m
    induction m with
    | zero => exact hSL
    | succ m ih =>
      rintro _ ⟨D, hD, E, hE, rfl⟩
      exact ⟨D, ih hD, E, ih hE, rfl⟩
  have hSn_sub : bracketSeq S n ⊆ ({0} : Set (TauCeti.derivationLieAlgebra k B)) := by
    intro D hD
    obtain ⟨x, hx, rfl⟩ := bracketSeq_subset_derivedSeries L n (hseq_sub n hD)
    rw [SetLike.mem_coe, hn, LieSubmodule.mem_bot] at hx
    simp [hx]
  have hzero : IsWeaklyLocallyFiniteDerSet ({0} : Set (TauCeti.derivationLieAlgebra k B)) := by
    rw [IsWeaklyLocallyFiniteDerSet, Set.image_singleton,
      Module.End.isWeaklyLocallyFiniteSet_singleton_iff]
    exact Module.End.isLocallyFinite_zero
  have hSwlf : IsWeaklyLocallyFiniteDerSet S := main_theorem hSlfd hSbr ⟨n, hzero.mono hSn_sub⟩
  rw [← hspan]
  exact hSwlf.lieSpan

/-- Let $B$ be derivation-finite and $L \le \mathrm{Der}_k(B)$ a weakly locally finite Lie
subalgebra. If $\Delta \subseteq \mathrm{LFD}_k(B)$ satisfies $[\Delta, \Delta] \subseteq L$ and
$[\Delta, L] \subseteq L$, then the Lie subalgebra
$M = \langle \Delta \cup L \rangle_{\mathrm{Lie}}$ is weakly locally finite and satisfies
$[M, M] \subseteq L$. -/
theorem corollary_extension_by_lfd [IsDerivationFinite k B]
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    (hL : IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B)))
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hΔlfd : Δ ⊆ lfd k B)
    (hΔΔ : ∀ D ∈ Δ, ∀ E ∈ Δ, ⁅D, E⁆ ∈ L)
    (hΔL : ∀ D ∈ Δ, ∀ E ∈ L, ⁅D, E⁆ ∈ L) :
    let M := LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B)
      (Δ ∪ (L : Set (TauCeti.derivationLieAlgebra k B)))
    IsWeaklyLocallyFiniteDerSet (M : Set (TauCeti.derivationLieAlgebra k B)) ∧
      ∀ D ∈ M, ∀ E ∈ M, ⁅D, E⁆ ∈ L := by
  let S : Set (TauCeti.derivationLieAlgebra k B) := Δ ∪ (L : Set (TauCeti.derivationLieAlgebra k B))
  let M := LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) S
  have hSlfd : S ⊆ lfd k B := Set.union_subset hΔlfd hL.subset_lfd
  have hSS : ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ L := by
    intro D hD E hE
    rcases hD with hDΔ | hDL <;> rcases hE with hEΔ | hEL
    · exact hΔΔ D hDΔ E hEΔ
    · exact hΔL D hDΔ E hEL
    · rw [← lie_skew]
      exact L.neg_mem (hΔL E hEΔ D hDL)
    · exact L.lie_mem hDL hEL
  have hSbr : ∀ D ∈ S, ∀ E ∈ S, ⁅D, E⁆ ∈ S := fun D hD E hE ↦ Or.inr (hSS D hD E hE)
  have hS1sub : bracketSeq S 1 ⊆ (L : Set (TauCeti.derivationLieAlgebra k B)) := by
    rintro _ ⟨D, hD, E, hE, rfl⟩
    exact hSS D hD E hE
  have hSwlf : IsWeaklyLocallyFiniteDerSet S := main_theorem hSlfd hSbr ⟨1, hL.mono hS1sub⟩
  refine ⟨hSwlf.lieSpan, ?_⟩
  have hML : ∀ D ∈ M, ∀ E ∈ L, ⁅D, E⁆ ∈ L := by
    intro D hD
    induction hD using LieSubalgebra.lieSpan_induction with
    | mem F hF => exact fun E hE ↦ hSS F hF E (Or.inr hE)
    | zero =>
      intro E _
      rw [zero_lie]
      exact L.zero_mem
    | add F₁ F₂ _ _ ih₁ ih₂ =>
      intro E hE
      rw [add_lie]
      exact L.add_mem (ih₁ E hE) (ih₂ E hE)
    | smul c F _ ih =>
      intro E hE
      rw [smul_lie]
      exact L.smul_mem c (ih E hE)
    | lie F₁ F₂ _ _ ih₁ ih₂ =>
      intro E hE
      rw [lie_lie]
      exact L.sub_mem (ih₁ _ (ih₂ E hE)) (ih₂ _ (ih₁ E hE))
  have hMS : ∀ D ∈ M, ∀ E ∈ S, ⁅D, E⁆ ∈ L := by
    intro D hD E hE
    induction hD using LieSubalgebra.lieSpan_induction with
    | mem F hF => exact hSS F hF E hE
    | zero =>
      rw [zero_lie]
      exact L.zero_mem
    | add F₁ F₂ _ _ ih₁ ih₂ =>
      rw [add_lie]
      exact L.add_mem ih₁ ih₂
    | smul c F _ ih =>
      rw [smul_lie]
      exact L.smul_mem c ih
    | lie F₁ F₂ hF₁ hF₂ ih₁ ih₂ =>
      rw [lie_lie]
      exact L.sub_mem (hML F₁ hF₁ _ ih₂) (hML F₂ hF₂ _ ih₁)
  intro D hD E hE
  induction hE using LieSubalgebra.lieSpan_induction with
  | mem F hF => exact hMS D hD F hF
  | zero =>
    rw [lie_zero]
    exact L.zero_mem
  | add F₁ F₂ _ _ ih₁ ih₂ =>
    rw [lie_add]
    exact L.add_mem ih₁ ih₂
  | smul c F _ ih =>
    rw [lie_smul]
    exact L.smul_mem c ih
  | lie F₁ F₂ hF₁ hF₂ ih₁ ih₂ =>
    rw [leibniz_lie]
    have h1 : ⁅⁅D, F₁⁆, F₂⁆ ∈ L := by
      rw [← lie_skew]
      exact L.neg_mem (hML F₂ hF₂ _ ih₁)
    have h2 : ⁅F₁, ⁅D, F₂⁆⁆ ∈ L := hML F₁ hF₁ _ ih₂
    exact L.add_mem h1 h2

end Corollaries

end LocallyFiniteDerivation
