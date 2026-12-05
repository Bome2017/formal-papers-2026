/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Terpai, "A note on numerical symmetry
   of the product-zero variety", arXiv:2607.09386 (v1), https://arxiv.org/abs/2607.09386.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09386.StrataDimension

import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Irreducible Components, Component Counting, and `F_{\vec d}` (`arXiv:2607.09386`, Sec. 2)

This module formalizes the bridge from the Zariski geometry of `Σ_{\vec d}` (`productZeroVariety V`)
to the minimal-`y`-degree part of the `x^0`-coefficient of `genPoly d` from Section 2
(`\label{sec:trunk}`) of Tamás Terpai's *A note on numerical symmetry of the product-zero variety*
(`symm.tex`, `arXiv:2607.09386v1`):

1. **Top-dimensional irreducible components and codimension**:
   - `TopIrreducibleComponents X`: irreducible components of `X` of maximal Krull dimension,
   - `TopZeroRankSeq d`: zero-terminal admissible rank sequences `r` minimizing `codimDelta d r`,
   - `productZeroCodim V`: codimension `dim QuiverRep V - dim productZeroVariety V` in
     `QuiverRep V`.
2. **Component classification (`symm.tex` lines 55–57)**:
   - `productZeroVariety_eq_iUnion_closure_rankStratum`: finite closed irreducible cover by
     closures of `rankStratum V r`,
   - `mem_irreducibleComponents_productZeroVariety_iff`: the irreducible components of `Σ_{\vec d}`
     are precisely the closures of strata `H_{\vec d}(\vec r)` not lying in the closure of
     another zero-terminal stratum,
   - `topZeroRankSeqEquivTopIrreducibleComponents`: explicit bijection between minimal-codimension
     zero-terminal rank sequences and `TopIrreducibleComponents ↥(productZeroVariety V)`.
3. **Generating-polynomial identification (`symm.tex` lines 67–72)**:
   - `topologicalKrullDim_productZeroVariety_eq_of_nonempty` and
     `topologicalKrullDim_productZeroVariety_eq_bot`,
   - `productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly`,
   - `card_topIrreducibleComponents_eq_trailingCoeff_coeff_zero_genPoly`.

## Source correspondence

- Component classification and 1-to-1 correspondence with top-dimensional strata (`symm.tex`
  lines 55–57): `productZeroVariety_eq_iUnion_closure_rankStratum`,
  `mem_irreducibleComponents_productZeroVariety_iff`,
  `topZeroRankSeqEquivTopIrreducibleComponents`.
- Codimension and top-component count from `x^0`-coefficient of `F_{\vec d}` (`symm.tex` lines
  67–72): `topologicalKrullDim_productZeroVariety_eq_of_nonempty`,
  `productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly`,
  `card_topIrreducibleComponents_eq_trailingCoeff_coeff_zero_genPoly`.

-/

public section

namespace Papers.arxiv_2607_09386

open scoped BigOperators
open AlgebraicGeometry TopologicalSpace

/-! ### Top-dimensional components and minimal-codimension rank sequences -/

section Definitions

/-- Top-dimensional irreducible components of a topological space `X`: irreducible components of
`X` whose subspace topological Krull dimension equals `topologicalKrullDim X`. -/
@[expose]
def TopIrreducibleComponents (X : Type*) [TopologicalSpace X] : Type _ :=
  {C : irreducibleComponents X // topologicalKrullDim C.1 = topologicalKrullDim X}

/-- Unfolding lemma for `TopIrreducibleComponents`. -/
theorem topIrreducibleComponents_def (X : Type*) [TopologicalSpace X] :
    TopIrreducibleComponents X =
      {C : irreducibleComponents X // topologicalKrullDim C.1 = topologicalKrullDim X} :=
  rfl

/-- Zero-terminal admissible rank sequences `r` achieving minimal `codimDelta d r` among all
`ZeroRankSeq d`. -/
@[expose]
def TopZeroRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) : Type :=
  {r : ZeroRankSeq d // ∀ s : ZeroRankSeq d, codimDelta d r.1.1 ≤ codimDelta d s.1.1}

/-- Unfolding lemma for `TopZeroRankSeq`. -/
theorem topZeroRankSeq_def {n : ℕ} (d : Fin (n + 1) → ℕ) :
    TopZeroRankSeq d =
      {r : ZeroRankSeq d // ∀ s : ZeroRankSeq d, codimDelta d r.1.1 ≤ codimDelta d s.1.1} :=
  rfl

noncomputable instance instFintypeTopZeroRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) :
    Fintype (TopZeroRankSeq d) := by
  classical
  exact Subtype.fintype _

/-- `TopZeroRankSeq d` is nonempty if and only if `ZeroRankSeq d` is nonempty. -/
theorem nonempty_topZeroRankSeq_iff {n : ℕ} (d : Fin (n + 1) → ℕ) :
    Nonempty (TopZeroRankSeq d) ↔ Nonempty (ZeroRankSeq d) := by
  constructor
  · rintro ⟨r⟩; exact ⟨r.1⟩
  · rintro ⟨r₀⟩
    classical
    obtain ⟨r, _, hr⟩ := Finset.exists_min_image (Finset.univ : Finset (ZeroRankSeq d))
      (fun s : ZeroRankSeq d ↦ codimDelta d s.1.1) ⟨r₀, Finset.mem_univ r₀⟩
    exact ⟨⟨r, fun s ↦ hr s (Finset.mem_univ s)⟩⟩

/-- Every `TopZeroRankSeq d` achieves `(genPoly d).coeff 0`'s `natTrailingDegree`. -/
theorem codimDelta_topZeroRankSeq {n : ℕ} {d : Fin (n + 1) → ℕ} (r : TopZeroRankSeq d) :
    codimDelta d r.1.1.1 = ((genPoly d).coeff 0).natTrailingDegree :=
  (natTrailingDegree_coeff_zero_genPoly d r.1 r.2).symm

/-- Cardinality of `TopZeroRankSeq d` equals the trailing `y`-coefficient of
`(genPoly d).coeff 0`. -/
theorem card_topZeroRankSeq_eq_trailingCoeff {n : ℕ} (d : Fin (n + 1) → ℕ) :
    (Nat.card (TopZeroRankSeq d) : ℤ) = ((genPoly d).coeff 0).trailingCoeff := by
  classical
  rcases isEmpty_or_nonempty (ZeroRankSeq d) with hemp | hne
  · have : IsEmpty (TopZeroRankSeq d) := ⟨fun r ↦ hemp.false r.1⟩
    have hcoeff0 : (genPoly d).coeff 0 = 0 := by
      by_contra hne0
      exact hemp.false ((coeff_zero_genPoly_ne_zero_iff d).1 hne0).some
    simp [hcoeff0]
  · obtain ⟨r₀⟩ := (nonempty_topZeroRankSeq_iff d).2 hne
    rw [trailingCoeff_coeff_zero_genPoly d r₀.1 r₀.2]
    let e : TopZeroRankSeq d ≃
        {r : ZeroRankSeq d // codimDelta d r.1.1 = codimDelta d r₀.1.1.1} :=
      { toFun := fun r ↦ ⟨r.1, le_antisymm (r.2 r₀.1) (r₀.2 r.1)⟩
        invFun := fun r ↦ ⟨r.1, fun s ↦ (r.2).symm ▸ r₀.2 s⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Codimension `dim H_{\vec d} - dim Σ_{\vec d}` of the product-zero variety inside
`QuiverRep V` when `Σ_{\vec d}` is nonempty (`1 ≤ n ∨ finrank ℂ (V 0) = 0`), equal to `0` on
the empty case `n = 0 ∧ finrank ℂ (V 0) > 0` (`ambientDim d = 0`). -/
@[expose]
noncomputable def productZeroCodim {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] : ℕ :=
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  Module.finrank ℂ (QuiverRep V) -
    ENat.toNat (WithBot.unbotD 0 (@topologicalKrullDim ↥(productZeroVariety V) _))

/-- Unfolding lemma for `productZeroCodim`. -/
theorem productZeroCodim_def {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    productZeroCodim V =
      let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
      Module.finrank ℂ (QuiverRep V) -
        ENat.toNat (WithBot.unbotD 0 (@topologicalKrullDim ↥(productZeroVariety V) _)) :=
  rfl

end Definitions

/-! ### Component classification and 1-to-1 correspondence (`symm.tex` lines 55–57) -/

section Components

/-- For every `r : ZeroRankSeq d`, the Zariski closure of `rankStratum V r` lies inside
`productZeroVariety V`. -/
theorem closure_rankStratum_subset_productZeroVariety {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r.1.1) ⊆
      productZeroVariety V := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  refine closure_minimal ?_ (isClosed_zariski_productZeroVariety V)
  rw [productZeroVariety_eq_iUnion_rankStratum]
  exact Set.subset_iUnion (fun s : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j)) ↦
    rankStratum V s.1.1) r

/-- Finite closed irreducible cover `Σ_{\vec d} = ⋃_{r : ZeroRankSeq d} cl H_{\vec d}(r)`. -/
theorem productZeroVariety_eq_iUnion_closure_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    productZeroVariety V =
      ⋃ r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j)),
        @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r.1.1) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  refine le_antisymm ?_ (Set.iUnion_subset (closure_rankStratum_subset_productZeroVariety V))
  rw [productZeroVariety_eq_iUnion_rankStratum]
  exact Set.iUnion_mono fun _ ↦ subset_closure

private noncomputable def zeroStratumSlice {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) : Set ↥(productZeroVariety V) :=
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  ((↑) : ↥(productZeroVariety V) → QuiverRep V) ⁻¹' closure (rankStratum V r.1.1)

private noncomputable def zeroStratumSliceHomeomorph {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    @Homeomorph ↥(zeroStratumSlice V r)
      ↥(@closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r.1.1))
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))))
      (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) :=
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  { toFun := fun x ↦ ⟨x.1.1, x.2⟩
    invFun := fun y ↦
      ⟨⟨y.1, closure_rankStratum_subset_productZeroVariety V r y.2⟩, y.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }

private lemma isClosed_zeroStratumSlice {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    @IsClosed ↥(productZeroVariety V)
      (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V)))
      (zeroStratumSlice V r) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  exact isClosed_closure.preimage continuous_subtype_val

private lemma isIrreducible_zeroStratumSlice {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    @IsIrreducible ↥(productZeroVariety V)
      (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V)))
      (zeroStratumSlice V r) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  have hirr_cl := isIrreducible_zariski_closure_rankStratum V r.1.2
  have _ : IrreducibleSpace ↥(closure (rankStratum V r.1.1)) :=
    Subtype.irreducibleSpace hirr_cl
  let f : ↥(closure (rankStratum V r.1.1)) → ↥(productZeroVariety V) :=
    fun y ↦ (zeroStratumSliceHomeomorph V r).symm y |>.1
  have hf_cont : Continuous f :=
    continuous_subtype_val.comp (zeroStratumSliceHomeomorph V r).symm.continuous
  have himg : f '' Set.univ = zeroStratumSlice V r := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, zeroStratumSlice, f,
      zeroStratumSliceHomeomorph]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  rw [← himg]
  exact (IrreducibleSpace.isIrreducible_univ _).image f hf_cont.continuousOn

private lemma topologicalKrullDim_zeroStratumSlice {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    @topologicalKrullDim ↥(zeroStratumSlice V r)
        (@instTopologicalSpaceSubtype _ _
          (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V)))) =
      ((ambientDim (fun j ↦ Module.finrank ℂ (V j)) -
        codimDelta (fun j ↦ Module.finrank ℂ (V j)) r.1.1 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  exact ((zeroStratumSliceHomeomorph V r).isHomeomorph.topologicalKrullDim_eq).trans
    (topologicalKrullDim_zariski_closure_rankStratum V r.1.2)

private lemma iUnion_zeroStratumSlice {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    (⋃ r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j)), zeroStratumSlice V r) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, zeroStratumSlice, Set.mem_preimage]
  have hmem := (Set.ext_iff.1 (productZeroVariety_eq_iUnion_closure_rankStratum V) x.1).1 x.2
  exact Set.mem_iUnion.1 hmem

private lemma zeroStratumSlice_subset_iff {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r₁ r₂ : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    zeroStratumSlice V r₁ ⊆ zeroStratumSlice V r₂ ↔
      @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r₁.1.1) ⊆
        @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r₂.1.1) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  constructor
  · intro hsub y hy
    exact hsub (show (⟨y, closure_rankStratum_subset_productZeroVariety V r₁ hy⟩ :
      ↥(productZeroVariety V)) ∈ zeroStratumSlice V r₁ from hy)
  · intro hsub x hx
    exact hsub hx

private lemma zeroStratumSlice_inj {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    Function.Injective (zeroStratumSlice V) := by
  intro r₁ r₂ heq
  have hcl :
      @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r₁.1.1) =
        @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r₂.1.1) :=
    Set.Subset.antisymm ((zeroStratumSlice_subset_iff V r₁ r₂).1 heq.subset)
      ((zeroStratumSlice_subset_iff V r₂ r₁).1 heq.symm.subset)
  exact Subtype.ext (closure_rankStratum_inj V hcl)

/-- Characterization of all irreducible components of `Σ_{\vec d}` (`symm.tex` lines 55–57):
they are precisely the Zariski closures of zero-terminal rank strata `H_{\vec d}(\vec r)` that
are not contained in the closure of any other zero-terminal stratum. -/
theorem mem_irreducibleComponents_productZeroVariety_iff {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (C : Set ↥(productZeroVariety V)) :
    C ∈ @irreducibleComponents ↥(productZeroVariety V)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) ↔
      ∃ r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j)),
        C = ((↑) : ↥(productZeroVariety V) → QuiverRep V) ⁻¹'
          (@closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V))
            (rankStratum V r.1.1)) ∧
        ∀ s : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j)),
          @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r.1.1) ⊆
            @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V))
              (rankStratum V s.1.1) → r = s := by
  classical
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace ↥(productZeroVariety V) :=
    @instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  let t : Finset (Set ↥(productZeroVariety V)) := Finset.univ.image (zeroStratumSlice V)
  have ht_closed : ∀ Z ∈ t, IsClosed Z := by
    intro Z hZ
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hZ
    exact isClosed_zeroStratumSlice V r
  have ht_cov : ∀ U : Set ↥(productZeroVariety V),
      U ⊆ ⋃₀ (t : Set (Set ↥(productZeroVariety V))) := by
    intro U x _
    have hx : x ∈ (⋃ r : ZeroRankSeq d, zeroStratumSlice V r) := by
      rw [iUnion_zeroStratumSlice]
      exact trivial
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_sUnion.2 ⟨zeroStratumSlice V r, by simp [t], hr⟩
  constructor
  · intro hC
    obtain ⟨Z, hZt, hCZ⟩ := isIrreducible_iff_sUnion_isClosed.1 hC.1 t ht_closed (ht_cov C)
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hZt
    have hEq : C = zeroStratumSlice V r :=
      hCZ.antisymm (hC.2 (isIrreducible_zeroStratumSlice V r) hCZ)
    refine ⟨r, hEq, fun s hrs ↦ ?_⟩
    have hsub : zeroStratumSlice V r ⊆ zeroStratumSlice V s :=
      (zeroStratumSlice_subset_iff V r s).2 hrs
    have hCs : zeroStratumSlice V s ⊆ zeroStratumSlice V r :=
      hEq ▸ hC.2 (isIrreducible_zeroStratumSlice V s) (hEq ▸ hsub)
    exact zeroStratumSlice_inj V (hsub.antisymm hCs)
  · rintro ⟨r, rfl, hmax⟩
    refine ⟨isIrreducible_zeroStratumSlice V r, fun U hU hsub ↦ ?_⟩
    obtain ⟨Z, hZt, hUZ⟩ := isIrreducible_iff_sUnion_isClosed.1 hU t ht_closed (ht_cov U)
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hZt
    have hrs : r = s := hmax s ((zeroStratumSlice_subset_iff V r s).1 (hsub.trans hUZ))
    exact hrs ▸ hUZ

/-- Exact topological Krull dimension of `Σ_{\vec d}` whenever `Σ_{\vec d}` is nonempty
(`1 ≤ n ∨ finrank ℂ (V 0) = 0`): it equals `ambientDim d - codimDelta d r₀` for any
minimal-codimension zero-terminal rank sequence `r₀ : TopZeroRankSeq d`. -/
theorem topologicalKrullDim_productZeroVariety_eq_dim_min {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r₀ : TopZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    @topologicalKrullDim ↥(productZeroVariety V)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
      ((ambientDim (fun j ↦ Module.finrank ℂ (V j)) -
        codimDelta (fun j ↦ Module.finrank ℂ (V j)) r₀.1.1.1 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace ↥(productZeroVariety V) :=
    @instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  have hcov : ∀ x : ↥(productZeroVariety V), ∃ r : ZeroRankSeq d, x ∈ zeroStratumSlice V r := by
    intro x
    have hx : x ∈ (⋃ r : ZeroRankSeq d, zeroStratumSlice V r) := by
      rw [iUnion_zeroStratumSlice]
      exact trivial
    exact Set.mem_iUnion.1 hx
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed (zeroStratumSlice V)
    (isClosed_zeroStratumSlice V) hcov]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun r ↦ ?_
    rw [topologicalKrullDim_zeroStratumSlice V r]
    have hle : ambientDim d - codimDelta d r.1.1 ≤ ambientDim d - codimDelta d r₀.1.1.1 :=
      Nat.sub_le_sub_left (r₀.2 r) _
    exact WithBot.coe_le_coe.2 (Nat.cast_le.2 hle)
  · refine le_iSup_of_le r₀.1 ?_
    rw [topologicalKrullDim_zeroStratumSlice V r₀.1]

/-- When `n = 0` and `finrank ℂ (V 0) ≠ 0`, `productZeroVariety V` is empty and has topological
Krull dimension `⊥`. -/
theorem topologicalKrullDim_productZeroVariety_eq_bot {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (h : ¬ (1 ≤ n ∨ Module.finrank ℂ (V 0) = 0)) :
    @topologicalKrullDim ↥(productZeroVariety V)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) = ⊥ := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace ↥(productZeroVariety V) :=
    @instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))
  have hemp : IsEmpty ↥(productZeroVariety V) := by
    rw [isEmpty_subtype]
    intro A hA
    exact h ((nonempty_productZeroVariety_iff V).1 ⟨A, hA⟩)
  have hemp_cl : IsEmpty (IrreducibleCloseds ↥(productZeroVariety V)) :=
    ⟨fun C ↦ let ⟨x, _⟩ := C.isIrreducible.nonempty; hemp.false x⟩
  exact Order.krullDim_eq_bot

private lemma zeroStratumSlice_mem_irreducibleComponents_of_top {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : TopZeroRankSeq (fun j ↦ Module.finrank ℂ (V j))) :
    zeroStratumSlice V r.1 ∈ @irreducibleComponents ↥(productZeroVariety V)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace ↥(productZeroVariety V) :=
    @instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  rw [mem_irreducibleComponents_productZeroVariety_iff V]
  refine ⟨r.1, rfl, fun s hrs ↦ ?_⟩
  by_contra hne
  have hss : zeroStratumSlice V r.1 ⊂ zeroStratumSlice V s :=
    lt_of_le_of_ne ((zeroStratumSlice_subset_iff V r.1 s).2 hrs)
      fun heq ↦ hne (zeroStratumSlice_inj V heq)
  have hne_top :
      @topologicalKrullDim ↥(zeroStratumSlice V s) _ ≠ ⊤ := by
    rw [topologicalKrullDim_zeroStratumSlice V s]
    intro heq
    exact ENat.natCast_ne_top _ (WithBot.coe_injective heq)
  have hlt := (isIrreducible_zeroStratumSlice V s).topologicalKrullDim_lt
    (isClosed_zeroStratumSlice V r.1) hss hne_top
  rw [topologicalKrullDim_zeroStratumSlice V r.1, topologicalKrullDim_zeroStratumSlice V s] at hlt
  have hlt_nat : ambientDim d - codimDelta d r.1.1.1 < ambientDim d - codimDelta d s.1.1 := by
    exact_mod_cast hlt
  have hr_le : codimDelta d r.1.1.1 ≤ codimDelta d s.1.1 := r.2 s
  omega

/-- Explicit bijection between minimal-codimension zero-terminal rank sequences
`TopZeroRankSeq d` and top-dimensional irreducible components
`TopIrreducibleComponents ↥(productZeroVariety V)` (`symm.tex` lines 55–57). -/
noncomputable def topZeroRankSeqEquivTopIrreducibleComponents {n : ℕ}
    (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    TopZeroRankSeq (fun j ↦ Module.finrank ℂ (V j)) ≃
      @TopIrreducibleComponents ↥(productZeroVariety V)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) := by
  classical
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace ↥(productZeroVariety V) :=
    @instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  by_cases hne : Nonempty (ZeroRankSeq d)
  · let r₀ : TopZeroRankSeq d := Classical.choice ((nonempty_topZeroRankSeq_iff d).2 hne)
    let f : TopZeroRankSeq d → TopIrreducibleComponents ↥(productZeroVariety V) :=
      fun r ↦
        ⟨⟨zeroStratumSlice V r.1, zeroStratumSlice_mem_irreducibleComponents_of_top V r⟩, by
          rw [topologicalKrullDim_zeroStratumSlice V r.1,
            topologicalKrullDim_productZeroVariety_eq_dim_min V r₀,
            le_antisymm (r.2 r₀.1) (r₀.2 r.1)]⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
      have hslice : zeroStratumSlice V r₁.1 = zeroStratumSlice V r₂.1 :=
        congrArg (fun x : TopIrreducibleComponents ↥(productZeroVariety V) ↦ x.1.1) heq
      exact Subtype.ext (zeroStratumSlice_inj V hslice)
    have hf_surj : Function.Surjective f := by
      intro C
      have hC_mem := C.1.2
      rw [mem_irreducibleComponents_productZeroVariety_iff V] at hC_mem
      obtain ⟨s, hs_eq, _⟩ := hC_mem
      have hdim_eq : topologicalKrullDim ↥(zeroStratumSlice V s) =
          topologicalKrullDim ↥(productZeroVariety V) :=
        ((Homeomorph.setCongr hs_eq).isHomeomorph.topologicalKrullDim_eq).symm.trans C.2
      rw [topologicalKrullDim_zeroStratumSlice V s,
        topologicalKrullDim_productZeroVariety_eq_dim_min V r₀] at hdim_eq
      have hnat : ambientDim d - codimDelta d s.1.1 = ambientDim d - codimDelta d r₀.1.1.1 := by
        exact_mod_cast hdim_eq
      have hle_s : codimDelta d s.1.1 ≤ ambientDim d := codimDelta_le_ambientDim s.1.2
      have hle_r0 : codimDelta d r₀.1.1.1 ≤ ambientDim d := codimDelta_le_ambientDim r₀.1.1.2
      have hcodim : codimDelta d s.1.1 = codimDelta d r₀.1.1.1 := by omega
      have hs_top : ∀ t : ZeroRankSeq d, codimDelta d s.1.1 ≤ codimDelta d t.1.1 :=
        fun t ↦ hcodim ▸ r₀.2 t
      refine ⟨⟨s, hs_top⟩, Subtype.ext (Subtype.ext hs_eq.symm)⟩
    exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  · have hEmpty₁ : IsEmpty (TopZeroRankSeq d) := ⟨fun r ↦ hne ⟨r.1⟩⟩
    have hEmptyV : IsEmpty ↥(productZeroVariety V) := by
      rw [isEmpty_subtype]
      intro A hA
      rw [productZeroVariety_eq_iUnion_rankStratum, Set.mem_iUnion] at hA
      obtain ⟨r, _⟩ := hA
      exact hne ⟨r⟩
    have hEmpty₂ : IsEmpty (TopIrreducibleComponents ↥(productZeroVariety V)) :=
      ⟨fun C ↦ let ⟨x, _⟩ := C.1.2.1.nonempty; hEmptyV.false x⟩
    exact Equiv.equivOfIsEmpty _ _

end Components

/-! ### Generating-polynomial identification (`symm.tex` lines 67–72) -/

section GeneratingPolynomialConnection

/-- Codimension of `Σ_{\vec d}` in `H_{\vec d}` equals the minimal `y`-degree (`natTrailingDegree`)
of the `x^0`-coefficient of `F_{\vec d}(x, y)` (`symm.tex` lines 71–72). -/
theorem productZeroCodim_eq_natTrailingDegree_coeff_zero_genPoly {n : ℕ}
    (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    productZeroCodim V =
      ((genPoly (fun j ↦ Module.finrank ℂ (V j))).coeff 0).natTrailingDegree := by
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  rcases isEmpty_or_nonempty (ZeroRankSeq d) with hemp | hne
  · have hnot : ¬ (1 ≤ n ∨ Module.finrank ℂ (V 0) = 0) :=
      fun h ↦ hemp.false ((nonempty_zeroRankSeq_iff d).2 h).some
    have hn0 : n = 0 := by omega
    have hcoeff0 : (genPoly d).coeff 0 = 0 := by
      by_contra hne0
      exact hemp.false ((coeff_zero_genPoly_ne_zero_iff d).1 hne0).some
    rw [productZeroCodim, finrank_quiverRep,
      topologicalKrullDim_productZeroVariety_eq_bot V hnot, hcoeff0]
    have hzero : ambientDim (fun j ↦ Module.finrank ℂ (V j)) = 0 := by
      subst hn0
      exact ambientDim_zero _
    rw [hzero]
    simp
  · obtain ⟨r₀⟩ := (nonempty_topZeroRankSeq_iff (fun j ↦ Module.finrank ℂ (V j))).2 hne
    have hcodim :
        productZeroCodim V =
          ambientDim d - (ambientDim d - codimDelta d r₀.1.1.1) := by
      rw [productZeroCodim_def]
      dsimp only
      rw [finrank_quiverRep, topologicalKrullDim_productZeroVariety_eq_dim_min V r₀,
        ← WithBot.coe_natCast, WithBot.unbotD_coe, ENat.toNat_natCast]
    have hle : codimDelta d r₀.1.1.1 ≤ ambientDim d := codimDelta_le_ambientDim r₀.1.1.2
    have htrail : codimDelta d r₀.1.1.1 = ((genPoly d).coeff 0).natTrailingDegree :=
      codimDelta_topZeroRankSeq r₀
    rw [hcodim, ← htrail]
    omega

/-- Exact topological Krull dimension of `Σ_{\vec d}` in terms of `F_{\vec d}` whenever
`Σ_{\vec d}` is nonempty (`1 ≤ n ∨ finrank ℂ (V 0) = 0`). -/
theorem topologicalKrullDim_productZeroVariety_eq_of_nonempty {n : ℕ}
    (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (hne : 1 ≤ n ∨ Module.finrank ℂ (V 0) = 0) :
    @topologicalKrullDim ↥(productZeroVariety V)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
      ((ambientDim (fun j ↦ Module.finrank ℂ (V j)) -
        ((genPoly (fun j ↦ Module.finrank ℂ (V j))).coeff 0).natTrailingDegree : ℕ) :
        WithBot ℕ∞) := by
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  obtain ⟨r₀⟩ := (nonempty_topZeroRankSeq_iff d).2 ((nonempty_zeroRankSeq_iff d).2 hne)
  rw [topologicalKrullDim_productZeroVariety_eq_dim_min V r₀, codimDelta_topZeroRankSeq r₀]

/-- The number of top-dimensional irreducible components of `Σ_{\vec d}` equals the trailing
`y`-coefficient of `(genPoly d).coeff 0` (`symm.tex` lines 71–72). -/
theorem card_topIrreducibleComponents_eq_trailingCoeff_coeff_zero_genPoly {n : ℕ}
    (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    (@Nat.card (@TopIrreducibleComponents ↥(productZeroVariety V)
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V)))) : ℤ) =
      ((genPoly (fun j ↦ Module.finrank ℂ (V j))).coeff 0).trailingCoeff := by
  rw [← Nat.card_congr (topZeroRankSeqEquivTopIrreducibleComponents V),
    card_topZeroRankSeq_eq_trailingCoeff]

end GeneratingPolynomialConnection

end Papers.arxiv_2607_09386
