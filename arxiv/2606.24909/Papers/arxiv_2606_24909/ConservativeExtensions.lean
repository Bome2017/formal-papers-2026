module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehwan Kim, "Closure Atlases and
   Local-to-Global Obstructions in Finite Closure Systems", arXiv:2606.24909 (v1),
   https://arxiv.org/abs/2606.24909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24909.TruthSpaces
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Data.Set.Card

/-!
# Conservative Extensions and Truth-Region Pullback

Formalizes Section 5 (`sec:conservative-closure-extensions`) of Jaehwan Kim, *Closure Atlases
and Local-to-Global Obstructions in Finite Closure Systems* (`arXiv:2606.24909v1`).

## Main declarations

* `iicSubtypeOrderIso`, `toSubtypeClosure`, `closedsSubtypeOrderIso`: canonical order
  isomorphisms and conjugated closure operator identifying `Set.Iic Sig` with `Set ↥Sig`.
* `iicTruthRegion`, `iicSetTruthRegion`: truth regions for subset-scoped closure systems
  `ClosureOperator (Set.Iic Sig)`, equivalent to `TruthSpaces.truthRegion` and
  `TruthSpaces.setTruthRegion` under `closedsSubtypeOrderIso`.
* `IsConservativeExt`: conservative extension of subset-scoped closure systems
  `clY ⟨S.1, _⟩ ∩ SigX = clX S`.
* `conservativeExt_preserves_old_consequence`, `conservativeExt_preserves_closureEntails`:
  preservation of old-language closure consequences.
* `reductSet`, `reduct_isClosed`, `reductMap`, `subtypeReductMap`: old-language reducts of
  closed theories and the induced reduct map on full truth spaces.
* `reductMap_surjective`: surjectivity of the reduct map under conservativity.
* `old_truthRegion_pullback`, `old_setTruthRegion_pullback`: exact pullback of old truth regions
  under the reduct map in full truth spaces.
* `old_full_region_consequence_preserved`, `old_full_regionEntails_preserved`: preservation of
  old-language full region consequence.
* `example_conservative_extension_new_consequence`,
  `counterexample_nonconservative_creates_old_consequence`: two-sentence examples illustrating
  new-language consequences, unequal fiber cardinalities, and failure of conservativity.

## Source correspondence

* Definition `def:conservative-closure-extension`: `IsConservativeExt`.
* Lemma `lem:conservative-extension-preserves-old-consequence`:
  `conservativeExt_preserves_old_consequence`, `conservativeExt_preserves_closureEntails`.
* Restriction notation and Lemma `lem:reducts-of-closed-theories-are-closed`: `reductSet`,
  `reduct_isClosed`.
* Definition `def:reduct-map-full-truth-spaces`: `reductMap`, `subtypeReductMap`.
* Proposition `prop:reduct-map-surjective`: `reductMap_surjective`.
* Theorem `thm:old-truth-regions-pull-back-conservative-extension`: `old_truthRegion_pullback`,
  `old_setTruthRegion_pullback`, `old_truthRegion_pullback_subtype`,
  `old_setTruthRegion_pullback_subtype`.
* Corollary `cor:old-full-region-consequence-preserved`: `old_full_region_consequence_preserved`,
  `old_full_regionEntails_preserved`.
* Example `ex:conservative-extension-new-language-consequence` and cardinality Remark:
  `example_conservative_extension_new_consequence`.
* Counterexample `cex:nonconservative-extension-creates-old-consequence`:
  `counterexample_nonconservative_creates_old_consequence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24909

section SubsetScoped

variable {U I : Type*}

/-- Canonical order isomorphism between subsets of `Sig : Set U` (`Set.Iic Sig`) and `Set ↥Sig`,
identifying `S ⊆ Sig` with `Subtype.val ⁻¹' S` and `T : Set ↥Sig` with `Subtype.val '' T`. -/
def iicSubtypeOrderIso (Sig : Set U) : Set.Iic Sig ≃o Set ↥Sig where
  toFun S := Subtype.val ⁻¹' (S : Set U)
  invFun S := ⟨Subtype.val '' S, Subtype.coe_image_subset Sig S⟩
  left_inv S := Subtype.ext <| by
    dsimp only
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      Set.inter_eq_left.mpr S.2]
  right_inv S := Set.preimage_image_eq S Subtype.coe_injective
  map_rel_iff' {S₁ S₂} := by
    change Subtype.val ⁻¹' (S₁ : Set U) ⊆ Subtype.val ⁻¹' (S₂ : Set U) ↔
      (S₁ : Set U) ⊆ (S₂ : Set U)
    constructor
    · intro h x hx
      exact h (show (⟨x, S₁.2 hx⟩ : ↥Sig) ∈ Subtype.val ⁻¹' (S₁ : Set U) from hx)
    · intro h x hx
      exact h hx

/-- Definitional characterization of `iicSubtypeOrderIso`. -/
theorem iicSubtypeOrderIso_apply (Sig : Set U) (S : Set.Iic Sig) :
    iicSubtypeOrderIso Sig S = Subtype.val ⁻¹' (S : Set U) := by rfl

/-- Definitional characterization of `(iicSubtypeOrderIso Sig).symm`. -/
theorem iicSubtypeOrderIso_symm_apply (Sig : Set U) (S : Set ↥Sig) :
    (iicSubtypeOrderIso Sig).symm S = ⟨Subtype.val '' S, Subtype.coe_image_subset Sig S⟩ := by rfl

@[simp]
theorem mem_iicSubtypeOrderIso_iff {Sig : Set U} {S : Set.Iic Sig} {x : ↥Sig} :
    x ∈ iicSubtypeOrderIso Sig S ↔ (x : U) ∈ (S : Set U) :=
  Iff.rfl

@[simp]
theorem coe_iicSubtypeOrderIso_symm (Sig : Set U) (S : Set ↥Sig) :
    ((iicSubtypeOrderIso Sig).symm S : Set U) = Subtype.val '' S := by rfl

@[simp]
theorem image_val_iicSubtypeOrderIso (Sig : Set U) (S : Set.Iic Sig) :
    Subtype.val '' (iicSubtypeOrderIso Sig S : Set ↥Sig) = (S : Set U) :=
  congrArg Subtype.val ((iicSubtypeOrderIso Sig).symm_apply_apply S)

/-- Closure operator on `Set ↥Sig` conjugated from `cl : ClosureOperator (Set.Iic Sig)`. -/
def toSubtypeClosure (Sig : Set U) (cl : ClosureOperator (Set.Iic Sig)) :
    ClosureOperator (Set ↥Sig) :=
  cl.conjBy (iicSubtypeOrderIso Sig)

/-- Definitional characterization of `toSubtypeClosure`. -/
theorem toSubtypeClosure_def (Sig : Set U) (cl : ClosureOperator (Set.Iic Sig)) :
    toSubtypeClosure Sig cl = cl.conjBy (iicSubtypeOrderIso Sig) := by rfl

@[simp]
theorem toSubtypeClosure_apply (Sig : Set U) (cl : ClosureOperator (Set.Iic Sig))
    (S : Set ↥Sig) :
    toSubtypeClosure Sig cl S =
      Subtype.val ⁻¹' (cl ((iicSubtypeOrderIso Sig).symm S) : Set U) := by
  rfl

theorem mem_toSubtypeClosure_iic_iff {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    {S : Set.Iic Sig} {x : ↥Sig} :
    x ∈ toSubtypeClosure Sig cl (iicSubtypeOrderIso Sig S) ↔ (x : U) ∈ (cl S : Set U) := by
  simp [(iicSubtypeOrderIso Sig).symm_apply_apply S]

@[simp]
theorem isClosed_toSubtypeClosure_iff {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    {S : Set ↥Sig} :
    (toSubtypeClosure Sig cl).IsClosed S ↔ cl.IsClosed ((iicSubtypeOrderIso Sig).symm S) :=
  Iff.rfl

theorem isClosed_toSubtypeClosure_iic_iff {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    {T : Set.Iic Sig} :
    (toSubtypeClosure Sig cl).IsClosed (iicSubtypeOrderIso Sig T) ↔ cl.IsClosed T := by
  simp [(iicSubtypeOrderIso Sig).symm_apply_apply T]

/-- Canonical order isomorphism between `cl.Closeds` and `(toSubtypeClosure Sig cl).Closeds`. -/
def closedsSubtypeOrderIso (Sig : Set U) (cl : ClosureOperator (Set.Iic Sig)) :
    cl.Closeds ≃o (toSubtypeClosure Sig cl).Closeds where
  toFun T := ⟨iicSubtypeOrderIso Sig T.1, (isClosed_toSubtypeClosure_iic_iff).mpr T.2⟩
  invFun T := ⟨(iicSubtypeOrderIso Sig).symm T.1, (isClosed_toSubtypeClosure_iff).mp T.2⟩
  left_inv T := Subtype.ext ((iicSubtypeOrderIso Sig).symm_apply_apply T.1)
  right_inv T := Subtype.ext ((iicSubtypeOrderIso Sig).apply_symm_apply T.1)
  map_rel_iff' {T₁ T₂} := by
    change iicSubtypeOrderIso Sig T₁.1 ≤ iicSubtypeOrderIso Sig T₂.1 ↔ T₁ ≤ T₂
    exact (iicSubtypeOrderIso Sig).le_iff_le

/-- Definitional characterization of `closedsSubtypeOrderIso`. -/
theorem closedsSubtypeOrderIso_apply (Sig : Set U) (cl : ClosureOperator (Set.Iic Sig))
    (T : cl.Closeds) :
    (closedsSubtypeOrderIso Sig cl T : Set ↥Sig) = iicSubtypeOrderIso Sig T.1 := by
  rfl

/-- Definitional characterization of `(closedsSubtypeOrderIso Sig cl).symm`. -/
theorem closedsSubtypeOrderIso_symm_apply (Sig : Set U) (cl : ClosureOperator (Set.Iic Sig))
    (T : (toSubtypeClosure Sig cl).Closeds) :
    ((closedsSubtypeOrderIso Sig cl).symm T : Set.Iic Sig) =
      (iicSubtypeOrderIso Sig).symm T.1 := by
  rfl

@[simp]
theorem mem_closedsSubtypeOrderIso_iff {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    {T : cl.Closeds} {x : ↥Sig} :
    x ∈ (closedsSubtypeOrderIso Sig cl T : Set ↥Sig) ↔ (x : U) ∈ (T.1 : Set U) :=
  Iff.rfl

@[simp]
theorem coe_mem_closedsSubtypeOrderIso_symm_iff {Sig : Set U}
    {cl : ClosureOperator (Set.Iic Sig)} {T : (toSubtypeClosure Sig cl).Closeds} {x : ↥Sig} :
    (x : U) ∈ (((closedsSubtypeOrderIso Sig cl).symm T : Set.Iic Sig) : Set U) ↔
      x ∈ (T : Set ↥Sig) := by
  change (x : U) ∈ Subtype.val '' (T : Set ↥Sig) ↔ x ∈ (T : Set ↥Sig)
  exact Subtype.coe_injective.mem_set_image

/-- Truth region `V(φ)` of a sentence `φ : U` in an indexed family `τ : I → cl.Closeds`
for a subset-scoped closure operator `cl : ClosureOperator (Set.Iic Sig)`. -/
def iicTruthRegion {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    (τ : I → cl.Closeds) (φ : U) : Set I :=
  {i : I | φ ∈ (τ i).1.1}

/-- Definitional characterization of `iicTruthRegion`. -/
theorem iicTruthRegion_def {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    (τ : I → cl.Closeds) (φ : U) :
    iicTruthRegion τ φ = {i : I | φ ∈ (τ i).1.1} := by rfl

@[simp]
theorem mem_iicTruthRegion_iff {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    {τ : I → cl.Closeds} {φ : U} {i : I} :
    i ∈ iicTruthRegion τ φ ↔ φ ∈ (τ i).1.1 :=
  Iff.rfl

/-- Truth region `V(S)` of a set `S : Set U` in an indexed family `τ : I → cl.Closeds`
for a subset-scoped closure operator `cl : ClosureOperator (Set.Iic Sig)`. -/
def iicSetTruthRegion {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    (τ : I → cl.Closeds) (S : Set U) : Set I :=
  {i : I | S ⊆ (τ i).1.1}

/-- Definitional characterization of `iicSetTruthRegion`. -/
theorem iicSetTruthRegion_def {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    (τ : I → cl.Closeds) (S : Set U) :
    iicSetTruthRegion τ S = {i : I | S ⊆ (τ i).1.1} := by rfl

@[simp]
theorem mem_iicSetTruthRegion_iff {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    {τ : I → cl.Closeds} {S : Set U} {i : I} :
    i ∈ iicSetTruthRegion τ S ↔ S ⊆ (τ i).1.1 :=
  Iff.rfl

@[simp]
theorem iicSetTruthRegion_empty {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    (τ : I → cl.Closeds) :
    iicSetTruthRegion τ ∅ = Set.univ := by
  ext i
  simp

@[simp]
theorem iicSetTruthRegion_singleton {Sig : Set U} {cl : ClosureOperator (Set.Iic Sig)}
    (τ : I → cl.Closeds) (φ : U) :
    iicSetTruthRegion τ {φ} = iicTruthRegion τ φ := by
  ext i
  simp

@[simp]
theorem truthRegion_comp_closedsSubtypeOrderIso {Sig : Set U}
    {cl : ClosureOperator (Set.Iic Sig)} (τ : I → cl.Closeds) (φ : ↥Sig) :
    truthRegion (closedsSubtypeOrderIso Sig cl ∘ τ) φ = iicTruthRegion τ (φ : U) := by
  ext i
  simp

@[simp]
theorem setTruthRegion_comp_closedsSubtypeOrderIso {Sig : Set U}
    {cl : ClosureOperator (Set.Iic Sig)} (τ : I → cl.Closeds) (S : Set ↥Sig) :
    setTruthRegion (closedsSubtypeOrderIso Sig cl ∘ τ) S =
      iicSetTruthRegion τ (Subtype.val '' S) := by
  ext i
  simp [Set.subset_def]

theorem setTruthRegion_comp_closedsSubtypeOrderIso_iic {Sig : Set U}
    {cl : ClosureOperator (Set.Iic Sig)} (τ : I → cl.Closeds) (S : Set.Iic Sig) :
    setTruthRegion (closedsSubtypeOrderIso Sig cl ∘ τ) (iicSubtypeOrderIso Sig S) =
      iicSetTruthRegion τ (S : Set U) := by
  simp

theorem regionEntails_comp_closedsSubtypeOrderIso {Sig : Set U}
    {cl : ClosureOperator (Set.Iic Sig)} (τ : I → cl.Closeds) (S : Set ↥Sig) (φ : ↥Sig) :
    RegionEntails (closedsSubtypeOrderIso Sig cl ∘ τ) S φ ↔
      iicSetTruthRegion τ (Subtype.val '' S) ⊆ iicTruthRegion τ (φ : U) := by
  simp

theorem iicTruthRegion_id_eq_preimage {Sig : Set U} (cl : ClosureOperator (Set.Iic Sig))
    (φ : ↥Sig) :
    iicTruthRegion (id : cl.Closeds → cl.Closeds) (φ : U) =
      (closedsSubtypeOrderIso Sig cl) ⁻¹'
        truthRegion (id : (toSubtypeClosure Sig cl).Closeds → _) φ := by
  ext T
  simp

theorem iicSetTruthRegion_id_eq_preimage {Sig : Set U} (cl : ClosureOperator (Set.Iic Sig))
    (S : Set ↥Sig) :
    iicSetTruthRegion (id : cl.Closeds → cl.Closeds) (Subtype.val '' S) =
      (closedsSubtypeOrderIso Sig cl) ⁻¹'
        setTruthRegion (id : (toSubtypeClosure Sig cl).Closeds → _) S := by
  ext T
  simp [Set.subset_def]

theorem iicSetTruthRegion_id_iic_eq_preimage {Sig : Set U} (cl : ClosureOperator (Set.Iic Sig))
    (S : Set.Iic Sig) :
    iicSetTruthRegion (id : cl.Closeds → cl.Closeds) (S : Set U) =
      (closedsSubtypeOrderIso Sig cl) ⁻¹'
        setTruthRegion (id : (toSubtypeClosure Sig cl).Closeds → _)
          (iicSubtypeOrderIso Sig S) := by
  simpa using iicSetTruthRegion_id_eq_preimage cl (iicSubtypeOrderIso Sig S)

theorem regionEntails_toSubtypeClosure_id_iff {Sig : Set U}
    (cl : ClosureOperator (Set.Iic Sig)) (S : Set.Iic Sig) {φ : U} (hφ : φ ∈ Sig) :
    RegionEntails (id : (toSubtypeClosure Sig cl).Closeds → _)
        (iicSubtypeOrderIso Sig S) ⟨φ, hφ⟩ ↔
      iicSetTruthRegion (id : cl.Closeds → cl.Closeds) (S : Set U) ⊆
        iicTruthRegion (id : cl.Closeds → cl.Closeds) φ := by
  rw [regionEntails_iff, iicSetTruthRegion_id_iic_eq_preimage,
    iicTruthRegion_id_eq_preimage cl ⟨φ, hφ⟩]
  exact (closedsSubtypeOrderIso Sig cl).surjective.preimage_subset_preimage_iff.symm

theorem iic_full_truthRegion_representation {Sig : Set U}
    (cl : ClosureOperator (Set.Iic Sig)) (S : Set.Iic Sig) {φ : U} (hφ : φ ∈ Sig) :
    (iicSetTruthRegion (id : cl.Closeds → cl.Closeds) (S : Set U) ⊆
        iicTruthRegion (id : cl.Closeds → cl.Closeds) φ) ↔
      φ ∈ (cl S : Set U) := by
  rw [← regionEntails_toSubtypeClosure_id_iff cl S hφ, full_truthRegion_representation,
    closureEntails_iff]
  exact mem_toSubtypeClosure_iic_iff (x := ⟨φ, hφ⟩)

end SubsetScoped

section ConservativeExtensions

variable {U : Type*}

/-- Conservative extension (`def:conservative-closure-extension`): for `SigX ⊆ SigY`,
`clY` is conservative over `clX` if `clY(S) ∩ SigX = clX(S)` for every `S ⊆ SigX`. -/
def IsConservativeExt {SigX SigY : Set U} (hXY : SigX ⊆ SigY)
    (clX : ClosureOperator (Set.Iic SigX)) (clY : ClosureOperator (Set.Iic SigY)) : Prop :=
  ∀ S : Set.Iic SigX, (clY ⟨S.1, S.2.trans hXY⟩ : Set U) ∩ SigX = (clX S : Set U)

/-- Definitional characterization of `IsConservativeExt`. -/
theorem isConservativeExt_def {SigX SigY : Set U} (hXY : SigX ⊆ SigY)
    (clX : ClosureOperator (Set.Iic SigX)) (clY : ClosureOperator (Set.Iic SigY)) :
    IsConservativeExt hXY clX clY ↔
      ∀ S : Set.Iic SigX, (clY ⟨S.1, S.2.trans hXY⟩ : Set U) ∩ SigX = (clX S : Set U) :=
  Iff.rfl

@[simp]
theorem isConservativeExt_iff {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)} :
    IsConservativeExt hXY clX clY ↔
      ∀ S : Set.Iic SigX, (clY ⟨S.1, S.2.trans hXY⟩ : Set U) ∩ SigX = (clX S : Set U) :=
  Iff.rfl

/-- Subset-binder characterization of `IsConservativeExt`. -/
theorem isConservativeExt_iff_subset {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)} :
    IsConservativeExt hXY clX clY ↔
      ∀ S : Set U, ∀ hS : S ⊆ SigX,
        (clY ⟨S, hS.trans hXY⟩ : Set U) ∩ SigX = (clX ⟨S, hS⟩ : Set U) :=
  ⟨fun hc S hS ↦ hc ⟨S, hS⟩, fun h S ↦ h S.1 S.2⟩

/-- Preservation of old consequence (`lem:conservative-extension-preserves-old-consequence`):
if `clY` is conservative over `clX`, then for `S ⊆ SigX` and `φ ∈ SigX`,
`φ ∈ clX(S) ↔ φ ∈ clY(S)`. -/
theorem conservativeExt_preserves_old_consequence {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (S : Set.Iic SigX) {φ : U} (hφ : φ ∈ SigX) :
    φ ∈ (clX S : Set U) ↔ φ ∈ (clY ⟨S.1, S.2.trans hXY⟩ : Set U) := by
  rw [← hc S]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hφ⟩⟩

/-- Closure-entailment equivalence on conjugated subtype closure operators for a conservative
extension (`lem:conservative-extension-preserves-old-consequence`). -/
theorem conservativeExt_preserves_closureEntails {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (S : Set ↥SigX) (φ : ↥SigX) :
    ClosureEntails (toSubtypeClosure SigX clX) S φ ↔
      ClosureEntails (toSubtypeClosure SigY clY)
        (Set.inclusion hXY '' S) (Set.inclusion hXY φ) := by
  have himg : Subtype.val '' (Set.inclusion hXY '' S) = Subtype.val '' S := by
    rw [← Set.image_comp]
    rfl
  let S' : Set.Iic SigX := (iicSubtypeOrderIso SigX).symm S
  have hY : (iicSubtypeOrderIso SigY).symm (Set.inclusion hXY '' S) =
      ⟨S'.1, S'.2.trans hXY⟩ := Subtype.ext himg
  rw [closureEntails_iff, closureEntails_iff, toSubtypeClosure_apply, toSubtypeClosure_apply]
  change (φ : U) ∈ (clX S' : Set U) ↔
    (φ : U) ∈ (clY ((iicSubtypeOrderIso SigY).symm (Set.inclusion hXY '' S)) : Set U)
  rw [hY]
  exact conservativeExt_preserves_old_consequence hc S' φ.2

/-- Old-language set reduct `T ↾[SigX] := T ∩ SigX`, bundled as a member of `Set.Iic SigX`. -/
def reductSet (SigX : Set U) (T : Set U) : Set.Iic SigX :=
  ⟨T ∩ SigX, Set.inter_subset_right⟩

/-- Notation `T ↾[SigX]` for `reductSet SigX T`. -/
scoped notation:70 T " ↾[" SigX "]" => reductSet SigX T

/-- Definitional characterization of `reductSet`. -/
theorem reductSet_def (SigX T : Set U) :
    reductSet SigX T = ⟨T ∩ SigX, Set.inter_subset_right⟩ := by rfl

@[simp]
theorem coe_reductSet (SigX T : Set U) :
    (reductSet SigX T : Set U) = T ∩ SigX := by rfl

theorem mem_reductSet_iff {SigX T : Set U} {φ : U} :
    φ ∈ (reductSet SigX T : Set U) ↔ φ ∈ T ∧ φ ∈ SigX :=
  Iff.rfl

/-- Reducts of closed theories are closed (`lem:reducts-of-closed-theories-are-closed`):
if `clY` is conservative over `clX` and `T ∈ Fix(clY)`, then `T ∩ SigX ∈ Fix(clX)`. -/
theorem reduct_isClosed {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (T : clY.Closeds) :
    clX.IsClosed (reductSet SigX (T.1 : Set U)) := by
  let TX : Set.Iic SigX := reductSet SigX (T.1 : Set U)
  have hsub : (⟨TX.1, TX.2.trans hXY⟩ : Set.Iic SigY) ≤ T.1 := by
    change (T.1 : Set U) ∩ SigX ⊆ (T.1 : Set U)
    exact Set.inter_subset_left
  have hclY : clY ⟨TX.1, TX.2.trans hXY⟩ ≤ T.1 := by
    calc
      clY ⟨TX.1, TX.2.trans hXY⟩ ≤ clY T.1 := clY.monotone hsub
      _ = T.1 := T.2.closure_eq
  have hclX : clX TX ≤ TX := by
    change (clX TX : Set U) ⊆ (TX : Set U)
    rw [← hc TX]
    exact Set.inter_subset_inter_left SigX hclY
  exact ClosureOperator.isClosed_iff_closure_le.mpr hclX

/-- Reduct map `ρ : Fix(clY) → Fix(clX)` on full truth spaces
(`def:reduct-map-full-truth-spaces`), sending `T` to `T ∩ SigX`. -/
def reductMap {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (T : clY.Closeds) : clX.Closeds :=
  ⟨reductSet SigX (T.1 : Set U), reduct_isClosed hc T⟩

/-- Definitional characterization of `reductMap`. -/
theorem reductMap_def {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (T : clY.Closeds) :
    (reductMap hc T : Set.Iic SigX) = reductSet SigX (T.1 : Set U) := by rfl

@[simp]
theorem coe_reductMap {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (T : clY.Closeds) :
    ((reductMap hc T : Set.Iic SigX) : Set U) = (T.1 : Set U) ∩ SigX := by rfl

/-- Induced reduct map on conjugated subtype closed theories
`(toSubtypeClosure SigY clY).Closeds → (toSubtypeClosure SigX clX).Closeds`. -/
def subtypeReductMap {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) :
    (toSubtypeClosure SigY clY).Closeds → (toSubtypeClosure SigX clX).Closeds :=
  (closedsSubtypeOrderIso SigX clX) ∘ reductMap hc ∘ (closedsSubtypeOrderIso SigY clY).symm

/-- Definitional characterization of `subtypeReductMap`. -/
theorem subtypeReductMap_def {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (T : (toSubtypeClosure SigY clY).Closeds) :
    subtypeReductMap hc T =
      closedsSubtypeOrderIso SigX clX
        (reductMap hc ((closedsSubtypeOrderIso SigY clY).symm T)) := by
  rfl

@[simp]
theorem coe_subtypeReductMap {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (T : (toSubtypeClosure SigY clY).Closeds) :
    (subtypeReductMap hc T : Set ↥SigX) = Set.inclusion hXY ⁻¹' (T : Set ↥SigY) := by
  ext x
  change x ∈ iicSubtypeOrderIso SigX
    (reductMap hc ((closedsSubtypeOrderIso SigY clY).symm T)).1 ↔
      Set.inclusion hXY x ∈ (T : Set ↥SigY)
  rw [mem_iicSubtypeOrderIso_iff, coe_reductMap]
  simp only [Set.mem_inter_iff, x.2, and_true]
  exact coe_mem_closedsSubtypeOrderIso_symm_iff (x := Set.inclusion hXY x)

/-- Surjectivity of the reduct map (`prop:reduct-map-surjective`): every old closed theory
`C ∈ Fix(clX)` is the reduct of `clY(C) ∈ Fix(clY)`. -/
theorem reductMap_surjective {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) :
    Function.Surjective (reductMap hc) := by
  intro C
  refine ⟨clY.toCloseds ⟨C.1.1, C.1.2.trans hXY⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_reductMap]
  change (clY ⟨C.1.1, C.1.2.trans hXY⟩ : Set U) ∩ SigX = (C.1 : Set U)
  rw [hc C.1]
  exact congrArg Subtype.val C.2.closure_eq

/-- Surjectivity of `subtypeReductMap`. -/
theorem subtypeReductMap_surjective {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) :
    Function.Surjective (subtypeReductMap hc) :=
  (closedsSubtypeOrderIso SigX clX).surjective.comp
    ((reductMap_surjective hc).comp (closedsSubtypeOrderIso SigY clY).symm.surjective)

/-- Truth-region pullback under conservative extension, sentence case
(`thm:old-truth-regions-pull-back-conservative-extension`): for `φ ∈ SigX`,
`V_{F_Y}(φ) = ρ⁻¹(V_{F_X}(φ))`. -/
theorem old_truthRegion_pullback {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) {φ : U} (hφ : φ ∈ SigX) :
    iicTruthRegion (id : clY.Closeds → clY.Closeds) φ =
      (reductMap hc) ⁻¹' iicTruthRegion (id : clX.Closeds → clX.Closeds) φ := by
  ext T
  simp [hφ]

/-- `TruthSpaces.truthRegion` version of `old_truthRegion_pullback` on conjugated subtype full
truth spaces. -/
theorem old_truthRegion_pullback_subtype {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (φ : ↥SigX) :
    truthRegion (id : (toSubtypeClosure SigY clY).Closeds → _) (Set.inclusion hXY φ) =
      (subtypeReductMap hc) ⁻¹'
        truthRegion (id : (toSubtypeClosure SigX clX).Closeds → _) φ := by
  ext T
  simp [Set.inclusion]

/-- Truth-region pullback under conservative extension, set case
(`thm:old-truth-regions-pull-back-conservative-extension`): for `S ⊆ SigX`,
`V_{F_Y}(S) = ρ⁻¹(V_{F_X}(S))`. -/
theorem old_setTruthRegion_pullback {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (S : Set.Iic SigX) :
    iicSetTruthRegion (id : clY.Closeds → clY.Closeds) S.1 =
      (reductMap hc) ⁻¹' iicSetTruthRegion (id : clX.Closeds → clX.Closeds) S.1 := by
  ext T
  simp only [mem_iicSetTruthRegion_iff, Set.mem_preimage, id_eq, coe_reductMap,
    Set.subset_inter_iff]
  exact (and_iff_left S.2).symm

/-- `TruthSpaces.setTruthRegion` version of `old_setTruthRegion_pullback` on conjugated subtype
full truth spaces. -/
theorem old_setTruthRegion_pullback_subtype {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (S : Set ↥SigX) :
    setTruthRegion (id : (toSubtypeClosure SigY clY).Closeds → _) (Set.inclusion hXY '' S) =
      (subtypeReductMap hc) ⁻¹'
        setTruthRegion (id : (toSubtypeClosure SigX clX).Closeds → _) S := by
  ext T
  simp [Set.image_subset_iff]

/-- Preservation of old full region consequence (`cor:old-full-region-consequence-preserved`):
for `S ⊆ SigX` and `φ ∈ SigX`, `V_{F_X}(S) ⊆ V_{F_X}(φ) ↔ V_{F_Y}(S) ⊆ V_{F_Y}(φ)`. -/
theorem old_full_region_consequence_preserved {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (S : Set.Iic SigX) {φ : U} (hφ : φ ∈ SigX) :
    (iicSetTruthRegion (id : clX.Closeds → clX.Closeds) S.1 ⊆
        iicTruthRegion (id : clX.Closeds → clX.Closeds) φ) ↔
      (iicSetTruthRegion (id : clY.Closeds → clY.Closeds) S.1 ⊆
        iicTruthRegion (id : clY.Closeds → clY.Closeds) φ) := by
  rw [iic_full_truthRegion_representation clX S hφ]
  rw [iic_full_truthRegion_representation clY ⟨S.1, S.2.trans hXY⟩ (hXY hφ)]
  exact conservativeExt_preserves_old_consequence hc S hφ

/-- `TruthSpaces.RegionEntails` version of `old_full_region_consequence_preserved` on conjugated
subtype full truth spaces. -/
theorem old_full_regionEntails_preserved {SigX SigY : Set U} {hXY : SigX ⊆ SigY}
    {clX : ClosureOperator (Set.Iic SigX)} {clY : ClosureOperator (Set.Iic SigY)}
    (hc : IsConservativeExt hXY clX clY) (S : Set ↥SigX) (φ : ↥SigX) :
    RegionEntails (id : (toSubtypeClosure SigX clX).Closeds → _) S φ ↔
      RegionEntails (id : (toSubtypeClosure SigY clY).Closeds → _)
        (Set.inclusion hXY '' S) (Set.inclusion hXY φ) := by
  rw [full_truthRegion_representation, full_truthRegion_representation]
  exact conservativeExt_preserves_closureEntails hc S φ

end ConservativeExtensions

section Examples

/-- Old sentence universe `Σ_X = {p}` in `TwoSent`. -/
def sigP : Set TwoSent := {.p}

/-- Extended sentence universe `Σ_Y = {p, q}` in `TwoSent`. -/
def sigPQ : Set TwoSent := {.p, .q}

theorem sigP_subset_sigPQ : sigP ⊆ sigPQ := by
  intro x hx
  rw [sigP, Set.mem_singleton_iff] at hx
  subst hx
  exact Set.mem_insert TwoSent.p {TwoSent.q}

private def sigPQIso : Set TwoSent ≃o Set.Iic sigPQ where
  toFun S := ⟨S, fun x _ ↦ by cases x <;> simp [sigPQ]⟩
  invFun S := S.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Identity closure operator on `Σ_X = {p}`. -/
def exClX : ClosureOperator (Set.Iic sigP) :=
  ClosureOperator.id (Set.Iic sigP)

/-- Closure operator on `Σ_Y = {p, q}` restricted from `pqClosure`. -/
def exClY : ClosureOperator (Set.Iic sigPQ) :=
  pqClosure.conjBy sigPQIso

@[simp]
theorem coe_exClX (S : Set.Iic sigP) :
    (exClX S : Set TwoSent) = (S : Set TwoSent) := by rfl

@[simp]
theorem coe_exClY (S : Set.Iic sigPQ) :
    (exClY S : Set TwoSent) = pqClosure (S : Set TwoSent) := by
  rfl

/-- Conservativity of `exClY` over `exClX`
(`ex:conservative-extension-new-language-consequence`). -/
theorem ex_isConservativeExt : IsConservativeExt sigP_subset_sigPQ exClX exClY := by
  intro S
  ext x
  simp only [coe_exClY, coe_exClX, Set.mem_inter_iff, mem_pqClosure_iff]
  constructor
  · rintro ⟨hx | ⟨_, rfl⟩, hxP⟩
    · exact hx
    · simp [sigP] at hxP
  · intro hx
    exact ⟨Or.inl hx, S.2 hx⟩

/-- Closed theory `∅` in `exClX`. -/
def exClXEmpty : exClX.Closeds :=
  ⟨⟨∅, Set.empty_subset _⟩, trivial⟩

/-- Closed theory `{p}` in `exClX`. -/
def exClXP : exClX.Closeds :=
  ⟨⟨{.p}, Set.singleton_subset_iff.mpr (by simp [sigP])⟩, trivial⟩

@[simp]
theorem coe_exClXEmpty : ((exClXEmpty : Set.Iic sigP) : Set TwoSent) = ∅ := by rfl

@[simp]
theorem coe_exClXP : ((exClXP : Set.Iic sigP) : Set TwoSent) = {.p} := by rfl

private lemma exClXEmpty_ne_exClXP : exClXEmpty ≠ exClXP := by
  intro h
  have := congrArg (fun T : exClX.Closeds ↦ TwoSent.p ∈ (T.1 : Set TwoSent)) h
  simp at this

/-- Closed theory `∅` in `exClY`. -/
def exClYEmpty : exClY.Closeds :=
  ⟨⟨∅, Set.empty_subset _⟩, exClY.isClosed_iff.mpr <| Subtype.ext <| by
    change (exClY ⟨∅, Set.empty_subset _⟩ : Set TwoSent) = _
    rw [coe_exClY]; ext x; cases x <;> simp⟩

/-- Closed theory `{q}` in `exClY`. -/
def exClYQ : exClY.Closeds :=
  ⟨⟨{.q}, Set.singleton_subset_iff.mpr (by simp [sigPQ])⟩,
    exClY.isClosed_iff.mpr <| Subtype.ext <| by
      change (exClY ⟨{.q}, Set.singleton_subset_iff.mpr (by simp [sigPQ])⟩ : Set TwoSent) = _
      rw [coe_exClY]; ext x; cases x <;> simp⟩

/-- Closed theory `{p, q}` in `exClY`. -/
def exClYPQ : exClY.Closeds :=
  ⟨⟨{.p, .q}, fun x _ ↦ by cases x <;> simp [sigPQ]⟩,
    exClY.isClosed_iff.mpr <| Subtype.ext <| by
      change (exClY ⟨{.p, .q}, fun x _ ↦ by cases x <;> simp [sigPQ]⟩ : Set TwoSent) = _
      rw [coe_exClY]; ext x; cases x <;> simp⟩

@[simp]
theorem coe_exClYEmpty : ((exClYEmpty : Set.Iic sigPQ) : Set TwoSent) = ∅ := by rfl

@[simp]
theorem coe_exClYQ : ((exClYQ : Set.Iic sigPQ) : Set TwoSent) = {.q} := by rfl

@[simp]
theorem coe_exClYPQ : ((exClYPQ : Set.Iic sigPQ) : Set TwoSent) = {.p, .q} := by rfl

private lemma exClYEmpty_ne_exClYQ : exClYEmpty ≠ exClYQ := by
  intro h
  have := congrArg (fun T : exClY.Closeds ↦ TwoSent.q ∈ (T.1 : Set TwoSent)) h
  simp at this

private lemma exClYEmpty_ne_exClYPQ : exClYEmpty ≠ exClYPQ := by
  intro h
  have := congrArg (fun T : exClY.Closeds ↦ TwoSent.p ∈ (T.1 : Set TwoSent)) h
  simp at this

private lemma exClYQ_ne_exClYPQ : exClYQ ≠ exClYPQ := by
  intro h
  have := congrArg (fun T : exClY.Closeds ↦ TwoSent.p ∈ (T.1 : Set TwoSent)) h
  simp at this

private lemma exClX_closeds_cases (T : exClX.Closeds) :
    T = exClXEmpty ∨ T = exClXP := by
  by_cases hp : TwoSent.p ∈ (T.1 : Set TwoSent)
  · right
    apply Subtype.ext; apply Subtype.ext
    ext x
    cases x with
    | p => simpa using hp
    | q =>
      have hq : TwoSent.q ∉ (T.1 : Set TwoSent) := fun hmem ↦ by
        have := T.1.2 hmem
        simp [sigP] at this
      simpa using hq
  · left
    apply Subtype.ext; apply Subtype.ext
    ext x
    cases x with
    | p => simpa using hp
    | q =>
      have hq : TwoSent.q ∉ (T.1 : Set TwoSent) := fun hmem ↦ by
        have := T.1.2 hmem
        simp [sigP] at this
      simpa using hq

private lemma exClY_closeds_cases (T : exClY.Closeds) :
    T = exClYEmpty ∨ T = exClYQ ∨ T = exClYPQ := by
  by_cases hp : TwoSent.p ∈ (T.1 : Set TwoSent)
  · have hq : TwoSent.q ∈ (T.1 : Set TwoSent) := by
      have hcl : (exClY T.1 : Set TwoSent) = (T.1 : Set TwoSent) :=
        congrArg Subtype.val T.2.closure_eq
      rw [← hcl, coe_exClY]
      simp [hp]
    right; right
    apply Subtype.ext; apply Subtype.ext
    ext x
    cases x with
    | p => simpa using hp
    | q => simpa using hq
  · by_cases hq : TwoSent.q ∈ (T.1 : Set TwoSent)
    · right; left
      apply Subtype.ext; apply Subtype.ext
      ext x
      cases x with
      | p => simpa using hp
      | q => simpa using hq
    · left
      apply Subtype.ext; apply Subtype.ext
      ext x
      cases x with
      | p => simpa using hp
      | q => simpa using hq

/-- Conservative extension adding a new-language consequence and unequal reduct fibers
(`ex:conservative-extension-new-language-consequence` and cardinality Remark): `exClY` is
conservative over `exClX`, validates `p ⊢_Y q`, has `|Fix(clX)| = 2` and `|Fix(clY)| = 3`,
has fiber cardinalities `|ρ⁻¹(∅)| = 2` and `|ρ⁻¹({p})| = 1`, and satisfies
`V_{F_Y}(p) = ρ⁻¹(V_{F_X}(p))`. -/
theorem example_conservative_extension_new_consequence :
    IsConservativeExt sigP_subset_sigPQ exClX exClY ∧
    TwoSent.q ∈
      (exClY ⟨{.p}, Set.singleton_subset_iff.mpr (by simp [sigPQ])⟩ : Set TwoSent) ∧
    (∀ T : exClX.Closeds, T = exClXEmpty ∨ T = exClXP) ∧
    (Set.univ : Set exClX.Closeds).ncard = 2 ∧
    (∀ T : exClY.Closeds, T = exClYEmpty ∨ T = exClYQ ∨ T = exClYPQ) ∧
    (Set.univ : Set exClY.Closeds).ncard = 3 ∧
    reductMap ex_isConservativeExt exClYEmpty = exClXEmpty ∧
    reductMap ex_isConservativeExt exClYQ = exClXEmpty ∧
    reductMap ex_isConservativeExt exClYPQ = exClXP ∧
    (reductMap ex_isConservativeExt) ⁻¹' {exClXEmpty} = {exClYEmpty, exClYQ} ∧
    ((reductMap ex_isConservativeExt) ⁻¹' {exClXEmpty}).ncard = 2 ∧
    (reductMap ex_isConservativeExt) ⁻¹' {exClXP} = {exClYPQ} ∧
    ((reductMap ex_isConservativeExt) ⁻¹' {exClXP}).ncard = 1 ∧
    iicTruthRegion (id : exClX.Closeds → exClX.Closeds) .p = {exClXP} ∧
    iicTruthRegion (id : exClY.Closeds → exClY.Closeds) .p = {exClYPQ} ∧
    iicTruthRegion (id : exClY.Closeds → exClY.Closeds) .p =
      (reductMap ex_isConservativeExt) ⁻¹'
        iicTruthRegion (id : exClX.Closeds → exClX.Closeds) .p := by
  have hUnivX : (Set.univ : Set exClX.Closeds) = {exClXEmpty, exClXP} := by
    ext T
    simpa using exClX_closeds_cases T
  have hUnivY : (Set.univ : Set exClY.Closeds) = {exClYEmpty, exClYQ, exClYPQ} := by
    ext T
    simpa using exClY_closeds_cases T
  have hrho0 : reductMap ex_isConservativeExt exClYEmpty = exClXEmpty := by
    apply Subtype.ext; apply Subtype.ext
    rw [coe_reductMap, coe_exClYEmpty, coe_exClXEmpty, Set.empty_inter]
  have hrhoQ : reductMap ex_isConservativeExt exClYQ = exClXEmpty := by
    apply Subtype.ext; apply Subtype.ext
    rw [coe_reductMap, coe_exClYQ, coe_exClXEmpty]
    ext x; cases x <;> simp [sigP]
  have hrhoPQ : reductMap ex_isConservativeExt exClYPQ = exClXP := by
    apply Subtype.ext; apply Subtype.ext
    rw [coe_reductMap, coe_exClYPQ, coe_exClXP]
    ext x; cases x <;> simp [sigP]
  have hfib0 :
      (reductMap ex_isConservativeExt) ⁻¹' {exClXEmpty} = {exClYEmpty, exClYQ} := by
    ext T
    rcases exClY_closeds_cases T with rfl | rfl | rfl
    · simp [hrho0]
    · simp [hrhoQ]
    · simp [hrhoPQ, exClXEmpty_ne_exClXP.symm, exClYEmpty_ne_exClYPQ.symm,
        exClYQ_ne_exClYPQ.symm]
  have hfibP :
      (reductMap ex_isConservativeExt) ⁻¹' {exClXP} = {exClYPQ} := by
    ext T
    rcases exClY_closeds_cases T with rfl | rfl | rfl
    · simp [hrho0, exClXEmpty_ne_exClXP, exClYEmpty_ne_exClYPQ]
    · simp [hrhoQ, exClXEmpty_ne_exClXP, exClYQ_ne_exClYPQ]
    · simp [hrhoPQ]
  have hcardY : ({exClYEmpty, exClYQ, exClYPQ} : Set exClY.Closeds).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair exClYQ_ne_exClYPQ]
    simp [exClYEmpty_ne_exClYQ, exClYEmpty_ne_exClYPQ]
  refine ⟨ex_isConservativeExt, by simp, exClX_closeds_cases, ?_, exClY_closeds_cases, ?_,
    hrho0, hrhoQ, hrhoPQ, hfib0, ?_, hfibP, ?_, ?_, ?_, ?_⟩
  · rw [hUnivX, Set.ncard_pair exClXEmpty_ne_exClXP]
  · rw [hUnivY, hcardY]
  · rw [hfib0, Set.ncard_pair exClYEmpty_ne_exClYQ]
  · rw [hfibP, Set.ncard_singleton]
  · ext T
    rcases exClX_closeds_cases T with rfl | rfl <;> simp [exClXEmpty_ne_exClXP]
  · ext T
    rcases exClY_closeds_cases T with rfl | rfl | rfl
    · simp [exClYEmpty_ne_exClYPQ]
    · simp [exClYQ_ne_exClYPQ]
    · simp
  · exact old_truthRegion_pullback ex_isConservativeExt (by simp [sigP])

private def univIicIso : Set TwoSent ≃o Set.Iic (Set.univ : Set TwoSent) where
  toFun S := ⟨S, Set.subset_univ S⟩
  invFun S := S.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Identity closure operator on `Set.Iic (Set.univ : Set TwoSent)`. -/
def cexClX : ClosureOperator (Set.Iic (Set.univ : Set TwoSent)) :=
  ClosureOperator.id (Set.Iic (Set.univ : Set TwoSent))

/-- Closure operator on `Set.Iic (Set.univ : Set TwoSent)` conjugated from `pqClosure`. -/
def cexClY : ClosureOperator (Set.Iic (Set.univ : Set TwoSent)) :=
  pqClosure.conjBy univIicIso

@[simp]
theorem coe_cexClX (S : Set.Iic (Set.univ : Set TwoSent)) :
    (cexClX S : Set TwoSent) = (S : Set TwoSent) := by rfl

@[simp]
theorem coe_cexClY (S : Set.Iic (Set.univ : Set TwoSent)) :
    (cexClY S : Set TwoSent) = pqClosure (S : Set TwoSent) := by rfl

/-- Nonconservative extension creating an old consequence
(`cex:nonconservative-extension-creates-old-consequence`): on `Σ_X = Σ_Y = {p, q}`,
adding `p ⊢_Y q` to the identity closure is not conservative, places `q ∈ clY({p})` with
`q ∉ clX({p})`, and creates `{p} ⊨_{F_Y} q` while `{p} ⊭_{F_X} q`. -/
theorem counterexample_nonconservative_creates_old_consequence :
    ¬ IsConservativeExt (Set.Subset.rfl : (Set.univ : Set TwoSent) ⊆ Set.univ) cexClX cexClY ∧
    TwoSent.q ∈ (cexClY ⟨{.p}, Set.subset_univ _⟩ : Set TwoSent) ∧
    TwoSent.q ∉ (cexClX ⟨{.p}, Set.subset_univ _⟩ : Set TwoSent) ∧
    RegionEntails
      (id : (toSubtypeClosure (Set.univ : Set TwoSent) cexClY).Closeds → _)
      {⟨.p, Set.mem_univ _⟩} ⟨.q, Set.mem_univ _⟩ ∧
    ¬ RegionEntails
      (id : (toSubtypeClosure (Set.univ : Set TwoSent) cexClX).Closeds → _)
      {⟨.p, Set.mem_univ _⟩} ⟨.q, Set.mem_univ _⟩ := by
  refine ⟨?_, by simp, by simp, ?_, ?_⟩
  · intro hc
    have h := hc ⟨{.p}, Set.subset_univ _⟩
    have hq : TwoSent.q ∈ (cexClX ⟨{.p}, Set.subset_univ _⟩ : Set TwoSent) := by
      rw [← h]
      simp
    simp at hq
  · rw [full_truthRegion_representation, closureEntails_iff, toSubtypeClosure_apply]
    simp
  · rw [full_truthRegion_representation, closureEntails_iff, toSubtypeClosure_apply]
    simp

end Examples

end Papers.arxiv_2606_24909
