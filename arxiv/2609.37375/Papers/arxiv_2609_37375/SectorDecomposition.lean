module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import Papers.arxiv_2609_37375.ConsistencyDichotomy

/-!
# Sector Decomposition of History Families and Finite Coarse-Graining Additivity

This module formalizes the orthogonal Hilbert-sum sector decomposition and block diagonalization of
history families (Theorem 4.7 `\label{thm:family}`) and finite coarse-graining weight additivity
(Remark 4.8 `\label{rem:additive}`) from Section 4.2 of Andrew
Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of Hilbert
spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `RecordFamily.FamilyClass`, `RecordFamily.mergerClassSubspace`, `RecordFamily.familySubspace`,
  `RecordFamily.mergerClassInFamily`, `RecordFamily.mergerClassSubspace_orthogonal`,
  `RecordFamily.orthogonalFamily_mergerClassInFamily`,
  `RecordFamily.familySubspace_hilbertSumEquiv`,
  `RecordFamily.quasiLocalAlgebra_mapsTo_mergerClassSubspace`,
  `RecordFamily.quasiLocalAlgebra_mapsTo_familySubspace`,
  `RecordFamily.mergerClassSubspace_superselection`, `RecordFamily.quasiLocalAlgebra_blockDiagonal`,
  `RecordFamily.familyRep`, `RecordFamily.mergerClassRep`, `RecordFamily.norm_mergerClassRep_le`,
  `RecordFamily.familyRep_blockDiagonal`,
  `BranchStructure.tendsto_dowkerHalliwellRatio_of_mergerClass_ne`,
  `BranchStructure.sector_decomposition`: sector decomposition and $\pi = \bigoplus_C \pi_C$
  block-diagonalization of history families (Theorem 4.7).
* `BranchStructure.coarseGrainedDecoherence`, `BranchStructure.coarseGrainedDiagonalSum`,
  `BranchStructure.coarseGrainedDecoherence_rel_defect_le`,
  `BranchStructure.tendsto_coarseGrainedDecoherence_div_diagonal`,
  `BranchStructure.finiteCoarseGrain_additivity`: finite coarse-graining interference suppression
  and limiting weight additivity (Remark 4.8).

## Source correspondence

* Section 4.2: Theorem 4.7 and Remark 4.8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology TensorProduct lp

universe u

section FamilyDecomposition

variable {X : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace RecordFamily

variable (r : RecordFamily X H)

/-- The merger equivalence classes actually realized by members of a history family
$\mathscr{F} \subseteq X^\infty$, forming the quotient $\mathscr{F} / {\sim}$. -/
@[ext]
structure FamilyClass (F : Set (History X)) where
  /-- Underlying merger equivalence class in `Quotient r.mergerSetoid`. -/
  toQuotient : Quotient r.mergerSetoid
  /-- Witness that this equivalence class contains a history in `F`. -/
  exists_mem : ∃ Ω ∈ F, Quotient.mk r.mergerSetoid Ω = toQuotient

/-- The closed subspace $\mathcal{H}_C = \overline{\mathrm{span}}\,\bigcup_{\boldsymbol{\Omega}
\in \mathscr{F} \cap C} \mathcal{H}_{R(\boldsymbol{\Omega})} \subset
\mathcal{H}_{\mathrm{reg}}^{\otimes \infty}$ associated with a family of histories
$\mathscr{F} \subseteq X^{\infty}$ and a merger equivalence class $C$. -/
noncomputable def mergerClassSubspace (F : Set (History X))
    (C : Quotient r.mergerSetoid) : Submodule ℂ (InfiniteTensorSpace H) :=
  (⨆ (Ω : History X) (_ : Ω ∈ F) (_ : Quotient.mk r.mergerSetoid Ω = C),
    sectorSubspace (r.recordSeq Ω)).topologicalClosure

theorem isClosed_mergerClassSubspace (F : Set (History X)) (C : Quotient r.mergerSetoid) :
    IsClosed (r.mergerClassSubspace F C : Set (InfiniteTensorSpace H)) :=
  Submodule.isClosed_topologicalClosure _

theorem sectorSubspace_le_mergerClassSubspace {F : Set (History X)}
    {C : Quotient r.mergerSetoid} {Ω : History X} (hΩ : Ω ∈ F)
    (hC : Quotient.mk r.mergerSetoid Ω = C) :
    sectorSubspace (r.recordSeq Ω) ≤ r.mergerClassSubspace F C := by
  unfold mergerClassSubspace
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  exact le_iSup_of_le Ω (le_iSup_of_le hΩ (le_iSup_of_le hC le_rfl))

private def weakClassOfStrong (c : StrongEquivClass H) :
    Quotient (weakEquivSetoid H) :=
  Quotient.liftOn c (fun R => Quotient.mk (weakEquivSetoid H) R)
    fun _ _ h => Quotient.sound h.weakEquiv

private def mergerToWeakClass (C : Quotient r.mergerSetoid) :
    Quotient (weakEquivSetoid H) :=
  Quotient.liftOn C (fun Ω => Quotient.mk (weakEquivSetoid H) (r.recordSeq Ω))
    fun _ _ h => Quotient.sound h

private theorem mergerToWeakClass_injective :
    Function.Injective r.mergerToWeakClass := by
  intro C₁ C₂
  refine Quotient.inductionOn₂ C₁ C₂ fun Ω Θ h => ?_
  change Quotient.mk (weakEquivSetoid H) (r.recordSeq Ω) =
    Quotient.mk (weakEquivSetoid H) (r.recordSeq Θ) at h
  exact Quotient.sound (@Quotient.exact _ (weakEquivSetoid H) _ _ h)

private def weakFiberSubspace (w : Quotient (weakEquivSetoid H)) :
    Submodule ℂ (InfiniteTensorSpace H) where
  carrier := {Φ : InfiniteTensorSpace H |
    ∀ i : StrongEquivClass H, weakClassOfStrong i ≠ w → Φ i = 0}
  add_mem' {Φ Ψ} hΦ hΨ i hi := by
    rw [lp.coeFn_add, Pi.add_apply, hΦ i hi, hΨ i hi, add_zero]
  zero_mem' _ _ := by rw [lp.coeFn_zero, Pi.zero_apply]
  smul_mem' z {Φ} hΦ i hi := by
    rw [lp.coeFn_smul, Pi.smul_apply, hΦ i hi, smul_zero]

private theorem isClosed_weakFiberSubspace (w : Quotient (weakEquivSetoid H)) :
    IsClosed (weakFiberSubspace w : Set (InfiniteTensorSpace H)) := by
  have heq : (weakFiberSubspace w : Set (InfiniteTensorSpace H)) =
      ⋂ (i : StrongEquivClass H) (_ : weakClassOfStrong i ≠ w),
        {Φ : InfiniteTensorSpace H | Φ i = 0} := by
    ext Φ
    simp [weakFiberSubspace]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact isClosed_eq (lp.lipschitzWith_one_eval 2 i).continuous continuous_const

private theorem mergerClassSubspace_le_weakFiberSubspace (F : Set (History X))
    (C : Quotient r.mergerSetoid) :
    r.mergerClassSubspace F C ≤ weakFiberSubspace (r.mergerToWeakClass C) := by
  unfold mergerClassSubspace
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_weakFiberSubspace _)
  refine iSup_le fun Ω => iSup_le fun _ => iSup_le fun hC => ?_
  subst hC
  intro Φ hΦ i hi
  rw [mem_sectorSubspace_iff] at hΦ
  exact hΦ i fun heq => hi (heq ▸ rfl)

/-- Distinct merger equivalence classes $C \neq C'$ have mutually orthogonal record subspaces
$\mathcal{H}_C \perp \mathcal{H}_{C'}$. -/
theorem mergerClassSubspace_orthogonal (F : Set (History X))
    {C C' : Quotient r.mergerSetoid} (hCC' : C ≠ C')
    ⦃Φ Ψ : InfiniteTensorSpace H⦄
    (hΦ : Φ ∈ r.mergerClassSubspace F C) (hΨ : Ψ ∈ r.mergerClassSubspace F C') :
    ⟪Φ, Ψ⟫ = 0 := by
  have hΦ' := r.mergerClassSubspace_le_weakFiberSubspace F C hΦ
  have hΨ' := r.mergerClassSubspace_le_weakFiberSubspace F C' hΨ
  have hw : r.mergerToWeakClass C ≠ r.mergerToWeakClass C' :=
    fun h => hCC' (r.mergerToWeakClass_injective h)
  rw [lp.inner_eq_tsum]
  have hzero : ∀ i : StrongEquivClass H, ⟪Φ i, Ψ i⟫ = 0 := by
    intro i
    by_cases hi : weakClassOfStrong i = r.mergerToWeakClass C
    · rw [hΨ' i (fun heq => hw (hi.symm.trans heq)), inner_zero_right]
    · rw [hΦ' i hi, inner_zero_left]
  simp [hzero]

/-- The total record Hilbert space $\mathcal{H}_{\mathscr{F}} =
\overline{\bigoplus_{C \in \mathscr{F}/{\sim}} \mathcal{H}_C} \subset
\mathcal{H}_{\mathrm{reg}}^{\otimes \infty}$ generated by a history family $\mathscr{F}$. -/
noncomputable def familySubspace (F : Set (History X)) : Submodule ℂ (InfiniteTensorSpace H) :=
  (⨆ (C : r.FamilyClass F), r.mergerClassSubspace F C.toQuotient).topologicalClosure

theorem isClosed_familySubspace (F : Set (History X)) :
    IsClosed (r.familySubspace F : Set (InfiniteTensorSpace H)) :=
  Submodule.isClosed_topologicalClosure _

theorem mergerClassSubspace_le_familySubspace (F : Set (History X)) (C : r.FamilyClass F) :
    r.mergerClassSubspace F C.toQuotient ≤ r.familySubspace F :=
  le_trans (le_iSup (fun C' : r.FamilyClass F => r.mergerClassSubspace F C'.toQuotient) C)
    (Submodule.le_topologicalClosure _)

/-- The total family space $\mathcal{H}_{\mathscr{F}}$ coincides with the closed span of all
sectors $\mathcal{H}_{R(\boldsymbol{\Omega})}$ for $\boldsymbol{\Omega} \in \mathscr{F}$. -/
theorem familySubspace_eq_iSup_sectorSubspace (F : Set (History X)) :
    r.familySubspace F =
      (⨆ (Ω : History X) (_ : Ω ∈ F), sectorSubspace (r.recordSeq Ω)).topologicalClosure := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    refine iSup_le fun C => Submodule.topologicalClosure_minimal _ ?_
      (Submodule.isClosed_topologicalClosure _)
    refine iSup_le fun Ω => iSup_le fun hΩ => iSup_le fun _ => ?_
    exact le_trans (le_iSup₂ (f := fun Ω _ => sectorSubspace (r.recordSeq Ω)) Ω hΩ)
      (Submodule.le_topologicalClosure _)
  · refine Submodule.topologicalClosure_minimal _ ?_ (r.isClosed_familySubspace F)
    refine iSup_le fun Ω => iSup_le fun hΩ => ?_
    let C : r.FamilyClass F := ⟨Quotient.mk r.mergerSetoid Ω, Ω, hΩ, rfl⟩
    exact le_trans (r.sectorSubspace_le_mergerClassSubspace hΩ rfl)
      (r.mergerClassSubspace_le_familySubspace F C)

/-- The merger-class subspace $\mathcal{H}_C$ realized as an internal closed submodule of
$\mathcal{H}_{\mathscr{F}}$. -/
noncomputable def mergerClassInFamily (F : Set (History X)) (C : r.FamilyClass F) :
    Submodule ℂ (r.familySubspace F) :=
  (r.mergerClassSubspace F C.toQuotient).comap (r.familySubspace F).subtype

theorem isClosed_mergerClassInFamily (F : Set (History X)) (C : r.FamilyClass F) :
    IsClosed (r.mergerClassInFamily F C : Set (r.familySubspace F)) :=
  (r.isClosed_mergerClassSubspace F C.toQuotient).preimage continuous_subtype_val

/-- The internal merger-class subspaces $\mathcal{H}_C \subset \mathcal{H}_{\mathscr{F}}$ form an
orthogonal family inside $\mathcal{H}_{\mathscr{F}}$. -/
theorem orthogonalFamily_mergerClassInFamily (F : Set (History X)) :
    OrthogonalFamily ℂ (fun C : r.FamilyClass F => ↥(r.mergerClassInFamily F C))
      (fun C : r.FamilyClass F => (r.mergerClassInFamily F C).subtypeₗᵢ) := by
  intro C₁ C₂ hne u v
  have hC_ne : C₁.toQuotient ≠ C₂.toQuotient := fun h => hne (FamilyClass.ext h)
  exact r.mergerClassSubspace_orthogonal F hC_ne u.2 v.2

/-- Canonical unitary identification of the internal summand `r.mergerClassInFamily F C` with the
ambient merger-class subspace `r.mergerClassSubspace F C.toQuotient`. -/
noncomputable def mergerClassInFamilyEquiv (F : Set (History X)) (C : r.FamilyClass F) :
    ↥(r.mergerClassInFamily F C) ≃ₗᵢ[ℂ] ↥(r.mergerClassSubspace F C.toQuotient) where
  toFun x := ⟨(x.1 : InfiniteTensorSpace H), x.2⟩
  invFun y := ⟨⟨y.1, r.mergerClassSubspace_le_familySubspace F C y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

section FamilyHilbertSum

variable [CompleteSpace H]

/-- Each merger class subspace $\mathcal{H}_C$ is invariant under the quasi-local register
algebra $\mathfrak{A}$. -/
theorem quasiLocalAlgebra_mapsTo_mergerClassSubspace (F : Set (History X))
    (C : Quotient r.mergerSetoid)
    {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H} (hA : A ∈ quasiLocalAlgebra H)
    {Φ : InfiniteTensorSpace H} (hΦ : Φ ∈ r.mergerClassSubspace F C) :
    A Φ ∈ r.mergerClassSubspace F C := by
  refine quasiLocalAlgebra_mapsTo_of_localRegisterOp (r.isClosed_mergerClassSubspace F C)
    (fun m B Ψ hΨ => ?_) hA hΦ
  let S : Submodule ℂ (InfiniteTensorSpace H) :=
    ⨆ (Ω : History X) (_ : Ω ∈ F) (_ : Quotient.mk r.mergerSetoid Ω = C),
      sectorSubspace (r.recordSeq Ω)
  have hS : S ≤ S.comap (localRegisterOp m B).toLinearMap := by
    refine iSup_le fun Ω => iSup_le fun hΩ => iSup_le fun hC χ hχ => ?_
    have hleS : sectorSubspace (r.recordSeq Ω) ≤ S :=
      le_iSup_of_le Ω (le_iSup_of_le hΩ (le_iSup_of_le hC le_rfl))
    exact hleS (localRegisterOp_mapsTo_sectorSubspace (r.recordSeq Ω) m B hχ)
  have hcl : S.topologicalClosure ≤
      (S.topologicalClosure).comap (localRegisterOp m B).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (hS.trans (Submodule.comap_mono
      (Submodule.le_topologicalClosure S)))
      ((Submodule.isClosed_topologicalClosure S).preimage (localRegisterOp m B).continuous)
  exact hcl hΨ

/-- Superselection across distinct merger equivalence classes: for $C \neq C'$, no
quasi-local observable $A \in \mathfrak{A}$ has nonvanishing matrix elements between $\mathcal{H}_C$
and $\mathcal{H}_{C'}$. -/
theorem mergerClassSubspace_superselection (F : Set (History X))
    {C C' : Quotient r.mergerSetoid} (hCC' : C ≠ C')
    {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H} (hA : A ∈ quasiLocalAlgebra H)
    ⦃Φ Ψ : InfiniteTensorSpace H⦄
    (hΦ : Φ ∈ r.mergerClassSubspace F C) (hΨ : Ψ ∈ r.mergerClassSubspace F C') :
    ⟪Φ, A Ψ⟫ = 0 :=
  r.mergerClassSubspace_orthogonal F hCC' hΦ
    (r.quasiLocalAlgebra_mapsTo_mergerClassSubspace F C' hA hΨ)

/-- Block-diagonality of the quasi-local register algebra $\mathfrak{A}$ across merger equivalence
classes: every $A \in \mathfrak{A}$ maps each $\mathcal{H}_C$ into itself and has vanishing inner
product $\langle \Phi, A \Psi\rangle = 0$ between vectors in distinct merger class subspaces. -/
theorem quasiLocalAlgebra_blockDiagonal (F : Set (History X))
    {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H} (hA : A ∈ quasiLocalAlgebra H) :
    (∀ (C : Quotient r.mergerSetoid) ⦃Φ : InfiniteTensorSpace H⦄,
      Φ ∈ r.mergerClassSubspace F C → A Φ ∈ r.mergerClassSubspace F C) ∧
      ∀ ⦃C C' : Quotient r.mergerSetoid⦄, C ≠ C' →
        ∀ ⦃Φ Ψ : InfiniteTensorSpace H⦄,
          Φ ∈ r.mergerClassSubspace F C → Ψ ∈ r.mergerClassSubspace F C' → ⟪Φ, A Ψ⟫ = 0 :=
  ⟨fun C _ hΦ => r.quasiLocalAlgebra_mapsTo_mergerClassSubspace F C hA hΦ,
    fun _ _ hCC' _ _ hΦ hΨ => r.mergerClassSubspace_superselection F hCC' hA hΦ hΨ⟩

noncomputable instance instCompleteSpaceFamilySubspace (F : Set (History X)) :
    CompleteSpace (r.familySubspace F) :=
  (r.isClosed_familySubspace F).completeSpace_coe

/-- The total family space $\mathcal{H}_{\mathscr{F}}$ is invariant under the quasi-local
register algebra $\mathfrak{A}$. -/
theorem quasiLocalAlgebra_mapsTo_familySubspace (F : Set (History X))
    {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H} (hA : A ∈ quasiLocalAlgebra H)
    {Φ : InfiniteTensorSpace H} (hΦ : Φ ∈ r.familySubspace F) :
    A Φ ∈ r.familySubspace F := by
  refine quasiLocalAlgebra_mapsTo_of_localRegisterOp (r.isClosed_familySubspace F)
    (fun m B Ψ hΨ => ?_) hA hΦ
  let S : Submodule ℂ (InfiniteTensorSpace H) :=
    ⨆ (C : r.FamilyClass F), r.mergerClassSubspace F C.toQuotient
  have hS : S ≤ S.comap (localRegisterOp m B).toLinearMap := by
    refine iSup_le fun C χ hχ => ?_
    exact (le_iSup (fun C' : r.FamilyClass F => r.mergerClassSubspace F C'.toQuotient) C)
      (r.quasiLocalAlgebra_mapsTo_mergerClassSubspace F C.toQuotient
        (localRegisterOp_mem_quasiLocalAlgebra m B) hχ)
  have hcl : S.topologicalClosure ≤
      (S.topologicalClosure).comap (localRegisterOp m B).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (hS.trans (Submodule.comap_mono
      (Submodule.le_topologicalClosure S)))
      ((Submodule.isClosed_topologicalClosure S).preimage (localRegisterOp m B).continuous)
  exact hcl hΨ

noncomputable instance instCompleteSpaceMergerClassInFamily (F : Set (History X))
    (C : r.FamilyClass F) : CompleteSpace (r.mergerClassInFamily F C) :=
  (r.isClosed_mergerClassInFamily F C).completeSpace_coe

omit [CompleteSpace H] in
theorem iSup_mergerClassInFamily_orthogonal_eq_bot (F : Set (History X)) :
    (⨆ C : r.FamilyClass F, r.mergerClassInFamily F C)ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  let K : Submodule ℂ (InfiniteTensorSpace H) :=
    LinearMap.ker (innerSL ℂ (x : InfiniteTensorSpace H)).toLinearMap
  have hK_closed : IsClosed (K : Set (InfiniteTensorSpace H)) :=
    isClosed_singleton.preimage (innerSL ℂ (x : InfiniteTensorSpace H)).continuous
  have hS : (⨆ C : r.FamilyClass F, r.mergerClassSubspace F C.toQuotient) ≤ K := by
    refine iSup_le fun C w hw => ?_
    have hwf : w ∈ r.familySubspace F := r.mergerClassSubspace_le_familySubspace F C hw
    have hwC : (⟨w, hwf⟩ : r.familySubspace F) ∈ r.mergerClassInFamily F C := hw
    have hwin : (⟨w, hwf⟩ : r.familySubspace F) ∈
        ⨆ C' : r.FamilyClass F, r.mergerClassInFamily F C' :=
      (le_iSup (fun C' : r.FamilyClass F => r.mergerClassInFamily F C') C) hwC
    have h0 : ⟪(⟨w, hwf⟩ : r.familySubspace F), x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hwin hx
    change ⟪(x : InfiniteTensorSpace H), w⟫ = 0
    exact inner_eq_zero_symm.mpr h0
  have hfam : r.familySubspace F ≤ K := by
    unfold familySubspace
    exact Submodule.topologicalClosure_minimal _ hS hK_closed
  have hxK : (x : InfiniteTensorSpace H) ∈ K := hfam x.2
  change ⟪(x : InfiniteTensorSpace H), (x : InfiniteTensorSpace H)⟫ = 0 at hxK
  rw [inner_self_eq_zero] at hxK
  exact Subtype.ext hxK

/-- Canonical Hilbert direct-sum equivalence $\mathcal{H}_{\mathscr{F}} \simeq
\overline{\bigoplus_{C \in \mathscr{F}/{\sim}} \mathcal{H}_C}$. -/
noncomputable def familySubspace_hilbertSumEquiv (F : Set (History X)) :
    ↥(r.familySubspace F) ≃ₗᵢ[ℂ]
      lp (fun C : r.FamilyClass F => ↥(r.mergerClassInFamily F C)) 2 :=
  Submodule.hilbertSumEquiv (r.mergerClassInFamily F)
    (r.orthogonalFamily_mergerClassInFamily F)
    (r.iSup_mergerClassInFamily_orthogonal_eq_bot F)

private noncomputable def familyRepMap (F : Set (History X)) (A : quasiLocalAlgebra H) :
    ↥(r.familySubspace F) →L[ℂ] ↥(r.familySubspace F) :=
  ContinuousLinearMap.codRestrict (A.1.comp (r.familySubspace F).subtypeL) (r.familySubspace F)
    fun ⟨_, hΦ⟩ => r.quasiLocalAlgebra_mapsTo_familySubspace F A.2 hΦ

@[simp] private theorem coe_familyRepMap_apply (F : Set (History X)) (A : quasiLocalAlgebra H)
    (Φ : ↥(r.familySubspace F)) :
    ((r.familyRepMap F A Φ : InfiniteTensorSpace H)) = A.1 (Φ : InfiniteTensorSpace H) := rfl

/-- The record representation $\pi$ of the quasi-local $C^*$-algebra $\mathfrak{A}$ on the
total family Hilbert space $\mathcal{H}_{\mathscr{F}}$. -/
noncomputable def familyRep (F : Set (History X)) :
    quasiLocalAlgebra H →⋆ₐ[ℂ] (↥(r.familySubspace F) →L[ℂ] ↥(r.familySubspace F)) where
  toFun := r.familyRepMap F
  map_one' := by ext ⟨Φ, hΦ⟩; rfl
  map_mul' A₁ A₂ := by ext ⟨Φ, hΦ⟩; rfl
  map_zero' := by ext ⟨Φ, hΦ⟩; rfl
  map_add' A₁ A₂ := by ext ⟨Φ, hΦ⟩; rfl
  commutes' z := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => Subtype.ext ?_
    change ((algebraMap ℂ (quasiLocalAlgebra H) z : quasiLocalAlgebra H).1 Φ) =
      ((algebraMap ℂ (↥(r.familySubspace F) →L[ℂ] ↥(r.familySubspace F)) z) ⟨Φ, hΦ⟩ :
        InfiniteTensorSpace H)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' A := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => ext_inner_left ℂ fun Ψ => ?_
    have hL :
        ⟪Ψ, r.familyRepMap F (star A) ⟨Φ, hΦ⟩⟫ = ⟪(Ψ : InfiniteTensorSpace H), (star A.1) Φ⟫ :=
      rfl
    have hR : ⟪Ψ, (star (r.familyRepMap F A)) ⟨Φ, hΦ⟩⟫ = ⟪r.familyRepMap F A Ψ, ⟨Φ, hΦ⟩⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hR' : ⟪r.familyRepMap F A Ψ, (⟨Φ, hΦ⟩ : ↥(r.familySubspace F))⟫ =
        ⟪A.1 (Ψ : InfiniteTensorSpace H), Φ⟫ := rfl
    have hA : ⟪(Ψ : InfiniteTensorSpace H), (star A.1) Φ⟫ =
        ⟪A.1 (Ψ : InfiniteTensorSpace H), Φ⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact hL.trans (hA.trans (hR'.symm.trans hR.symm))

@[simp] theorem coe_familyRep_apply (F : Set (History X)) (A : quasiLocalAlgebra H)
    (Φ : ↥(r.familySubspace F)) :
    ((r.familyRep F A Φ : InfiniteTensorSpace H)) = A.1 (Φ : InfiniteTensorSpace H) := by
  unfold familyRep familyRepMap
  rfl

theorem familyRep_mapsTo_mergerClassInFamily (F : Set (History X)) (A : quasiLocalAlgebra H)
    (C : r.FamilyClass F) ⦃Φ : ↥(r.familySubspace F)⦄ (hΦ : Φ ∈ r.mergerClassInFamily F C) :
    r.familyRep F A Φ ∈ r.mergerClassInFamily F C :=
  r.quasiLocalAlgebra_mapsTo_mergerClassSubspace F C.toQuotient A.2 hΦ

private noncomputable def mergerClassRepMap (F : Set (History X)) (C : r.FamilyClass F)
    (A : quasiLocalAlgebra H) :
    ↥(r.mergerClassInFamily F C) →L[ℂ] ↥(r.mergerClassInFamily F C) :=
  (r.familyRep F A).restrict (fun _ hΦ => r.familyRep_mapsTo_mergerClassInFamily F A C hΦ)

@[simp] private theorem coe_mergerClassRepMap_apply (F : Set (History X)) (C : r.FamilyClass F)
    (A : quasiLocalAlgebra H) (Φ : ↥(r.mergerClassInFamily F C)) :
    (((r.mergerClassRepMap F C A Φ : ↥(r.familySubspace F)) : InfiniteTensorSpace H)) =
      A.1 ((Φ : ↥(r.familySubspace F)) : InfiniteTensorSpace H) := by
  unfold mergerClassRepMap
  rw [ContinuousLinearMap.coe_restrict_apply, coe_familyRep_apply]

/-- The subrepresentation $\pi_C$ of $\mathfrak{A}$ restricted to the merger-class summand
$\mathcal{H}_C \subset \mathcal{H}_{\mathscr{F}}$. -/
noncomputable def mergerClassRep (F : Set (History X)) (C : r.FamilyClass F) :
    quasiLocalAlgebra H →⋆ₐ[ℂ]
      (↥(r.mergerClassInFamily F C) →L[ℂ] ↥(r.mergerClassInFamily F C)) where
  toFun := r.mergerClassRepMap F C
  map_one' := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => Subtype.ext (Subtype.ext ?_)
    rw [coe_mergerClassRepMap_apply]; rfl
  map_mul' A₁ A₂ := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => Subtype.ext (Subtype.ext ?_)
    rw [coe_mergerClassRepMap_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      coe_mergerClassRepMap_apply, coe_mergerClassRepMap_apply]; rfl
  map_zero' := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => Subtype.ext (Subtype.ext ?_)
    rw [coe_mergerClassRepMap_apply]; rfl
  map_add' A₁ A₂ := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => Subtype.ext (Subtype.ext ?_)
    rw [coe_mergerClassRepMap_apply, FunLike.coe_add, Pi.add_apply, Submodule.coe_add,
      Submodule.coe_add, coe_mergerClassRepMap_apply, coe_mergerClassRepMap_apply]; rfl
  commutes' z := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => Subtype.ext (Subtype.ext ?_)
    rw [coe_mergerClassRepMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' A := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => ext_inner_left ℂ fun Ψ => ?_
    have hL : ⟪Ψ, r.mergerClassRepMap F C (star A) ⟨Φ, hΦ⟩⟫ =
        ⟪((Ψ : ↥(r.familySubspace F)) : InfiniteTensorSpace H), (star A.1) Φ⟫ := by
      change ⟪((Ψ : ↥(r.familySubspace F)) : InfiniteTensorSpace H),
          ((r.mergerClassRepMap F C (star A) ⟨Φ, hΦ⟩ : ↥(r.familySubspace F)) :
            InfiniteTensorSpace H)⟫ = _
      rw [coe_mergerClassRepMap_apply]; rfl
    have hR : ⟪Ψ, (star (r.mergerClassRepMap F C A)) ⟨Φ, hΦ⟩⟫ =
        ⟪r.mergerClassRepMap F C A Ψ, ⟨Φ, hΦ⟩⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hR' : ⟪r.mergerClassRepMap F C A Ψ, (⟨Φ, hΦ⟩ : ↥(r.mergerClassInFamily F C))⟫ =
        ⟪A.1 ((Ψ : ↥(r.familySubspace F)) : InfiniteTensorSpace H), Φ⟫ := by
      change ⟪((r.mergerClassRepMap F C A Ψ : ↥(r.familySubspace F)) : InfiniteTensorSpace H),
          (Φ : InfiniteTensorSpace H)⟫ = _
      rw [coe_mergerClassRepMap_apply]
    have hA : ⟪((Ψ : ↥(r.familySubspace F)) : InfiniteTensorSpace H), (star A.1) Φ⟫ =
        ⟪A.1 ((Ψ : ↥(r.familySubspace F)) : InfiniteTensorSpace H), Φ⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact hL.trans (hA.trans (hR'.symm.trans hR.symm))

@[simp] theorem coe_mergerClassRep_apply (F : Set (History X)) (C : r.FamilyClass F)
    (A : quasiLocalAlgebra H) (Φ : ↥(r.mergerClassInFamily F C)) :
    (((r.mergerClassRep F C A Φ : ↥(r.familySubspace F)) : InfiniteTensorSpace H)) =
      A.1 ((Φ : ↥(r.familySubspace F)) : InfiniteTensorSpace H) := by
  unfold mergerClassRep
  exact r.coe_mergerClassRepMap_apply F C A Φ

theorem norm_mergerClassRep_le (F : Set (History X)) (C : r.FamilyClass F)
    (A : quasiLocalAlgebra H) :
    ‖r.mergerClassRep F C A‖ ≤ ‖r.familyRep F A‖ := by
  unfold mergerClassRep mergerClassRepMap
  exact (r.familyRep F A).norm_restrict_le
    (fun _ hΦ => r.familyRep_mapsTo_mergerClassInFamily F A C hΦ)

/-- Exact Hilbert direct-sum block diagonalization $\pi = \bigoplus_C \pi_C$ of the quasi-local
algebra representation on $\mathcal{H}_{\mathscr{F}}$. -/
theorem familyRep_blockDiagonal (F : Set (History X)) (A : quasiLocalAlgebra H) :
    (r.familySubspace_hilbertSumEquiv F :
        ↥(r.familySubspace F) →L[ℂ]
          lp (fun C : r.FamilyClass F => ↥(r.mergerClassInFamily F C)) 2) ∘L
      r.familyRep F A ∘L
      ((r.familySubspace_hilbertSumEquiv F).symm :
        lp (fun C : r.FamilyClass F => ↥(r.mergerClassInFamily F C)) 2 →L[ℂ]
          ↥(r.familySubspace F)) =
      lp.mapCLM 2 (fun C => r.mergerClassRep F C A)
        (norm_nonneg (r.familyRep F A)) (fun C => r.norm_mergerClassRep_le F C A) := by
  unfold familySubspace_hilbertSumEquiv
  refine (ContinuousLinearMap.conj_hilbertSumEquiv_eq_mapCLM
    (r.orthogonalFamily_mergerClassInFamily F)
    (r.iSup_mergerClassInFamily_orthogonal_eq_bot F) (r.familyRep F A)
    (fun C _ hΦ => r.familyRep_mapsTo_mergerClassInFamily F A C hΦ)).trans ?_
  refine lp.mapCLM_congr (funext fun C => ContinuousLinearMap.ext fun Φ =>
    Subtype.ext (Subtype.ext ?_)) _ _ _ _
  have h1 : (((((r.familyRep F A).restrict
      (fun _ h => r.familyRep_mapsTo_mergerClassInFamily F A C h)) Φ :
      ↥(r.familySubspace F)) : InfiniteTensorSpace H)) =
      A.1 ((Φ : ↥(r.familySubspace F)) : InfiniteTensorSpace H) := by
    rw [ContinuousLinearMap.coe_restrict_apply, coe_familyRep_apply]
  exact h1.trans (r.coe_mergerClassRep_apply F C A Φ).symm

end FamilyHilbertSum

end RecordFamily

namespace BranchStructure

variable [CompleteSpace H] (B : BranchStructure X H)

/-- Pairwise exact consistency of the merger quotient: for any two histories in distinct merger
equivalence classes $[\boldsymbol{\Omega}] \neq [\boldsymbol{\Theta}]$, the Dowker--Halliwell ratio
vanishes as $N \to \infty$. -/
theorem tendsto_dowkerHalliwellRatio_of_mergerClass_ne {Ω Θ : History X}
    (hne : Quotient.mk B.record.mergerSetoid Ω ≠ Quotient.mk B.record.mergerSetoid Θ) :
    Tendsto (fun N => B.dowkerHalliwellRatio Ω Θ N) atTop (𝓝 0) :=
  (B.consistency_dichotomy_not_equiv fun h => hne (Quotient.sound h)).1

/-- **Sector decomposition of history families**: for any family
$\mathscr{F} \subseteq X^\infty$, distinct merger classes have mutually orthogonal,
$\mathfrak{A}$-invariant subspaces with vanishing cross-class matrix elements; the representation
on $\mathcal{H}_{\mathscr{F}} = \overline{\bigoplus_C \mathcal{H}_C}$ block-diagonalizes as
$\pi = \bigoplus_C \pi_C$; and the induced product states are quasi-equivalent within each merger
class and mutually disjoint (with $\mathfrak{d}_N \to 0$) across distinct classes. -/
theorem sector_decomposition (F : Set (History X)) :
    (∀ ⦃C C' : Quotient B.record.mergerSetoid⦄, C ≠ C' →
      (∀ ⦃Φ Ψ : InfiniteTensorSpace H⦄,
        Φ ∈ B.record.mergerClassSubspace F C →
        Ψ ∈ B.record.mergerClassSubspace F C' → ⟪Φ, Ψ⟫ = 0) ∧
      (∀ ⦃A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H⦄,
        A ∈ quasiLocalAlgebra H →
        ∀ ⦃Φ Ψ : InfiniteTensorSpace H⦄,
          Φ ∈ B.record.mergerClassSubspace F C →
          Ψ ∈ B.record.mergerClassSubspace F C' → ⟪Φ, A Ψ⟫ = 0)) ∧
    (∀ ⦃C : Quotient B.record.mergerSetoid⦄
      ⦃A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H⦄,
      A ∈ quasiLocalAlgebra H →
      ∀ ⦃Φ : InfiniteTensorSpace H⦄,
        Φ ∈ B.record.mergerClassSubspace F C →
        A Φ ∈ B.record.mergerClassSubspace F C) ∧
    (∀ A : quasiLocalAlgebra H,
      (B.record.familySubspace_hilbertSumEquiv F :
          ↥(B.record.familySubspace F) →L[ℂ]
            lp (fun C : B.record.FamilyClass F => ↥(B.record.mergerClassInFamily F C)) 2) ∘L
        B.record.familyRep F A ∘L
        ((B.record.familySubspace_hilbertSumEquiv F).symm :
          lp (fun C : B.record.FamilyClass F => ↥(B.record.mergerClassInFamily F C)) 2 →L[ℂ]
            ↥(B.record.familySubspace F)) =
        lp.mapCLM 2 (fun C => B.record.mergerClassRep F C A)
          (norm_nonneg (B.record.familyRep F A))
          (fun C => B.record.norm_mergerClassRep_le F C A)) ∧
    (∀ ⦃Ω Θ : History X⦄,
      Quotient.mk B.record.mergerSetoid Ω ≠ Quotient.mk B.record.mergerSetoid Θ →
      Tendsto (fun N => B.dowkerHalliwellRatio Ω Θ N) atTop (𝓝 0) ∧
        StateDisjoint (productState (B.record.recordSeq Ω))
          (productState (B.record.recordSeq Θ))
          (productState_mem_stateSpace _) (productState_mem_stateSpace _)) ∧
    (∀ ⦃Ω Θ : History X⦄,
      Quotient.mk B.record.mergerSetoid Ω = Quotient.mk B.record.mergerSetoid Θ →
      StateQuasiEquiv (productState (B.record.recordSeq Ω))
        (productState (B.record.recordSeq Θ))
        (productState_mem_stateSpace _) (productState_mem_stateSpace _)) := by
  refine ⟨fun _ _ hCC' => ⟨B.record.mergerClassSubspace_orthogonal F hCC',
    fun _ hA _ _ hΦ hΨ => B.record.mergerClassSubspace_superselection F hCC' hA hΦ hΨ⟩,
    fun C _ hA _ hΦ => B.record.quasiLocalAlgebra_mapsTo_mergerClassSubspace F C hA hΦ,
    fun A => B.record.familyRep_blockDiagonal F A,
    fun _ _ hne => ⟨B.tendsto_dowkerHalliwellRatio_of_mergerClass_ne hne,
      (B.consistency_dichotomy_not_equiv fun hm => hne (Quotient.sound hm)).2.2.1⟩,
    fun _ _ heq =>
      (B.consistency_dichotomy_equiv (@Quotient.exact _ B.record.mergerSetoid _ _ heq)).2.2.2⟩

end BranchStructure

end FamilyDecomposition

section FiniteCoarseGraining

variable {X : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace BranchStructure

variable (B : BranchStructure X H)

/-- The coarse-grained decoherence weight $\mathcal{D}_N(s, s) =
\sum_{\boldsymbol{\Omega}, \boldsymbol{\Theta} \in s} \mathcal{D}_N(\boldsymbol{\Omega},
\boldsymbol{\Theta})$ of a finite collection $s$ of histories at truncation step $N$. -/
noncomputable def coarseGrainedDecoherence (s : Finset (History X)) (N : ℕ) : ℂ :=
  ∑ Ω ∈ s, ∑ Θ ∈ s, B.decoherenceFunctional Ω Θ N

/-- The sum of diagonal weights $\sum_{\boldsymbol{\Omega} \in s}
\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Omega}) =
\sum_{\boldsymbol{\Omega} \in s} |c_{\boldsymbol{\Omega}, N}|^2$ over a finite collection $s$. -/
noncomputable def coarseGrainedDiagonalSum (s : Finset (History X)) (N : ℕ) : ℝ :=
  ∑ Ω ∈ s, ‖B.amplitude Ω N‖ ^ 2

theorem coarseGrainedDiagonalSum_nonneg (s : Finset (History X)) (N : ℕ) :
    0 ≤ B.coarseGrainedDiagonalSum s N :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coarseGrainedDiagonalSum_pos {s : Finset (History X)} (hs : s.Nonempty) (N : ℕ) :
    0 < B.coarseGrainedDiagonalSum s N :=
  Finset.sum_pos (fun Ω _ => sq_pos_of_pos (norm_pos_iff.mpr (B.amplitude_ne_zero Ω N))) hs

theorem coarseGrainedDecoherence_sub_diagonalSum [DecidableEq (History X)]
    (s : Finset (History X)) (N : ℕ) :
    B.coarseGrainedDecoherence s N - (B.coarseGrainedDiagonalSum s N : ℂ) =
      ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, B.decoherenceFunctional Ω Θ N := by
  have hdiag : (B.coarseGrainedDiagonalSum s N : ℂ) =
      ∑ Ω ∈ s, B.decoherenceFunctional Ω Ω N := by
    unfold coarseGrainedDiagonalSum
    push_cast
    refine Finset.sum_congr rfl fun Ω _ => ?_
    exact_mod_cast (B.decoherenceFunctional_self Ω N).symm
  rw [coarseGrainedDecoherence, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Ω hΩ => ?_
  rw [← Finset.add_sum_erase s (fun Θ => B.decoherenceFunctional Ω Θ N) hΩ, add_sub_cancel_left]

private theorem norm_decoherenceFunctional_eq (Ω Θ : History X) (N : ℕ) :
    ‖B.decoherenceFunctional Ω Θ N‖ =
      ‖B.amplitude Ω N‖ * ‖B.amplitude Θ N‖ * ‖B.dowkerHalliwellRatio Ω Θ N‖ := by
  rw [B.dowkerHalliwellRatio_def, norm_div, Complex.norm_real]
  have hΩ : 0 < ‖B.amplitude Ω N‖ := norm_pos_iff.mpr (B.amplitude_ne_zero Ω N)
  have hΘ : 0 < ‖B.amplitude Θ N‖ := norm_pos_iff.mpr (B.amplitude_ne_zero Θ N)
  have hsqrt : Real.sqrt (‖B.amplitude Ω N‖ ^ 2 * ‖B.amplitude Θ N‖ ^ 2) =
      ‖B.amplitude Ω N‖ * ‖B.amplitude Θ N‖ := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΩ.le, Real.sqrt_sq hΘ.le]
  rw [hsqrt, Real.norm_of_nonneg (mul_pos hΩ hΘ).le, mul_div_cancel₀ _ (mul_pos hΩ hΘ).ne']

/-- **Finite-$N$ coarse-graining additivity defect bound**: the discrepancy between
the coarse-grained decoherence functional $\mathcal{D}_N(s, s)$ and the diagonal sum
$\sum_{\boldsymbol{\Omega} \in s} \mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Omega})$ is
bounded by $\frac{1}{2} \sum_{\boldsymbol{\Omega} \neq \boldsymbol{\Theta} \in s}
|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})| \cdot
\sum_{\boldsymbol{\Xi} \in s} \mathcal{D}_N(\boldsymbol{\Xi}, \boldsymbol{\Xi})$. -/
theorem coarseGrainedDecoherence_defect_le [DecidableEq (History X)]
    (s : Finset (History X)) (N : ℕ) :
    ‖B.coarseGrainedDecoherence s N - (B.coarseGrainedDiagonalSum s N : ℂ)‖ ≤
      ((1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.dowkerHalliwellRatio Ω Θ N‖) *
        B.coarseGrainedDiagonalSum s N := by
  rw [B.coarseGrainedDecoherence_sub_diagonalSum s N]
  have hterm : ∀ Ω ∈ s, ∀ Θ ∈ s.erase Ω,
      ‖B.decoherenceFunctional Ω Θ N‖ ≤
        (1 / 2 : ℝ) * ‖B.dowkerHalliwellRatio Ω Θ N‖ * B.coarseGrainedDiagonalSum s N := by
    intro Ω hΩ Θ hΘ
    have hΘ_ne : Θ ≠ Ω := (Finset.mem_erase.mp hΘ).1
    have hΘs : Θ ∈ s := (Finset.mem_erase.mp hΘ).2
    have hsub : ‖B.amplitude Ω N‖ ^ 2 + ‖B.amplitude Θ N‖ ^ 2 ≤
        B.coarseGrainedDiagonalSum s N := by
      have hpair : ({Ω, Θ} : Finset (History X)) ⊆ s := by
        intro Ξ hΞ
        rcases Finset.mem_insert.mp hΞ with rfl | hΞ
        · exact hΩ
        · exact (Finset.mem_singleton.mp hΞ) ▸ hΘs
      have hsum_pair : ∑ Ξ ∈ ({Ω, Θ} : Finset (History X)), ‖B.amplitude Ξ N‖ ^ 2 =
          ‖B.amplitude Ω N‖ ^ 2 + ‖B.amplitude Θ N‖ ^ 2 := by
        rw [Finset.sum_pair hΘ_ne.symm]
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => sq_nonneg _
    have hamgm : ‖B.amplitude Ω N‖ * ‖B.amplitude Θ N‖ ≤
        (1 / 2 : ℝ) * B.coarseGrainedDiagonalSum s N := by
      nlinarith [sq_nonneg (‖B.amplitude Ω N‖ - ‖B.amplitude Θ N‖)]
    rw [B.norm_decoherenceFunctional_eq Ω Θ N]
    calc
      ‖B.amplitude Ω N‖ * ‖B.amplitude Θ N‖ * ‖B.dowkerHalliwellRatio Ω Θ N‖
        ≤ ((1 / 2 : ℝ) * B.coarseGrainedDiagonalSum s N) * ‖B.dowkerHalliwellRatio Ω Θ N‖ :=
          mul_le_mul_of_nonneg_right hamgm (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖B.dowkerHalliwellRatio Ω Θ N‖ * B.coarseGrainedDiagonalSum s N := by ring
  calc
    ‖∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, B.decoherenceFunctional Ω Θ N‖
      ≤ ∑ Ω ∈ s, ‖∑ Θ ∈ s.erase Ω, B.decoherenceFunctional Ω Θ N‖ := norm_sum_le _ _
    _ ≤ ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.decoherenceFunctional Ω Θ N‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω,
          ((1 / 2 : ℝ) * ‖B.dowkerHalliwellRatio Ω Θ N‖ * B.coarseGrainedDiagonalSum s N) :=
        Finset.sum_le_sum fun Ω hΩ => Finset.sum_le_sum fun Θ hΘ => hterm Ω hΩ Θ hΘ
    _ = ((1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.dowkerHalliwellRatio Ω Θ N‖) *
          B.coarseGrainedDiagonalSum s N := by
        simp only [Finset.mul_sum, ← Finset.sum_mul]

/-- Normalized finite-$N$ coarse-graining additivity defect bound:
$$\left|\frac{\mathcal{D}_N(s, s)}{\sum_{\boldsymbol{\Omega} \in s}
\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Omega})} - 1\right| \le \frac{1}{2}
\sum_{\boldsymbol{\Omega} \neq \boldsymbol{\Theta} \in s}
|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})|.$$ -/
theorem coarseGrainedDecoherence_rel_defect_le [DecidableEq (History X)]
    {s : Finset (History X)} (hs : s.Nonempty) (N : ℕ) :
    ‖B.coarseGrainedDecoherence s N / (B.coarseGrainedDiagonalSum s N : ℂ) - 1‖ ≤
      (1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.dowkerHalliwellRatio Ω Θ N‖ := by
  have hpos : 0 < B.coarseGrainedDiagonalSum s N := B.coarseGrainedDiagonalSum_pos hs N
  have hcne : (B.coarseGrainedDiagonalSum s N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [← div_self hcne, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact div_le_of_le_mul₀ hpos.le (by positivity) (B.coarseGrainedDecoherence_defect_le s N)

/-- For any nonempty finite collection $s$ of pairwise merger-inequivalent histories, the ratio of
coarse-grained decoherence $\mathcal{D}_N(s, s)$ to the diagonal sum converges to $1$ as
$N \to \infty$. -/
theorem tendsto_coarseGrainedDecoherence_div_diagonal [CompleteSpace H]
    {s : Finset (History X)} (hs : s.Nonempty)
    (hpw : (s : Set (History X)).Pairwise fun Ω Θ =>
      Quotient.mk B.record.mergerSetoid Ω ≠ Quotient.mk B.record.mergerSetoid Θ) :
    Tendsto (fun N => B.coarseGrainedDecoherence s N / (B.coarseGrainedDiagonalSum s N : ℂ))
      atTop (𝓝 1) := by
  classical
  have hsum_zero : Tendsto (fun N =>
      (1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.dowkerHalliwellRatio Ω Θ N‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ _ ∈ s.erase Ω, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_const_nhds.mul (tendsto_finsetSum s fun Ω hΩ =>
      tendsto_finsetSum (s.erase Ω) fun Θ hΘ => ?_)
    have hne : Ω ≠ Θ := (Finset.mem_erase.mp hΘ).1.symm
    have hqne := hpw hΩ (Finset.mem_erase.mp hΘ).2 hne
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (B.tendsto_dowkerHalliwellRatio_of_mergerClass_ne hqne)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ => norm_nonneg _) (B.coarseGrainedDecoherence_rel_defect_le hs)

/-- **Additivity for finite coarse-grainings**: if $s$ is a finite collection of
pairwise merger-inequivalent histories whose normalized diagonal weights converge to $w(\Omega)$
under normalizations $Z_N > 0$, then all cross-class interference vanishes as $N \to \infty$ and
the normalized coarse-grained decoherence weight converges to the exact sum
$\sum_{\boldsymbol{\Omega} \in s} w(\boldsymbol{\Omega})$. -/
theorem finiteCoarseGrain_additivity [CompleteSpace H] {s : Finset (History X)}
    (hpw : (s : Set (History X)).Pairwise fun Ω Θ =>
      Quotient.mk B.record.mergerSetoid Ω ≠ Quotient.mk B.record.mergerSetoid Θ)
    (Z : ℕ → ℝ) (hZ : ∀ᶠ N in atTop, 0 < Z N) (w : History X → ℝ)
    (hw : ∀ Ω ∈ s, Tendsto (fun N => ‖B.amplitude Ω N‖ ^ 2 / Z N) atTop (𝓝 (w Ω))) :
    Tendsto (fun N => B.coarseGrainedDecoherence s N / (Z N : ℂ))
      atTop (𝓝 (∑ Ω ∈ s, (w Ω : ℂ))) := by
  classical
  have hdiag : Tendsto (fun N => B.coarseGrainedDiagonalSum s N / Z N) atTop
      (𝓝 (∑ Ω ∈ s, w Ω)) := by
    have heq : (fun N => B.coarseGrainedDiagonalSum s N / Z N) =
        fun N => ∑ Ω ∈ s, ‖B.amplitude Ω N‖ ^ 2 / Z N := by
      ext N; simp [coarseGrainedDiagonalSum, Finset.sum_div]
    rw [heq]
    exact tendsto_finsetSum s fun Ω hΩ => hw Ω hΩ
  have hdiagC : Tendsto (fun N => (B.coarseGrainedDiagonalSum s N : ℂ) / (Z N : ℂ)) atTop
      (𝓝 (∑ Ω ∈ s, (w Ω : ℂ))) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hdiag
    simpa [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_div] using h
  have hrel_zero : Tendsto (fun N =>
      (1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.dowkerHalliwellRatio Ω Θ N‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ _ ∈ s.erase Ω, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_const_nhds.mul (tendsto_finsetSum s fun Ω hΩ =>
      tendsto_finsetSum (s.erase Ω) fun Θ hΘ => ?_)
    have hne : Ω ≠ Θ := (Finset.mem_erase.mp hΘ).1.symm
    have hqne := hpw hΩ (Finset.mem_erase.mp hΘ).2 hne
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (B.tendsto_dowkerHalliwellRatio_of_mergerClass_ne hqne)
  have hdiff_bound : ∀ᶠ N in atTop,
      ‖B.coarseGrainedDecoherence s N / (Z N : ℂ) -
        (B.coarseGrainedDiagonalSum s N : ℂ) / (Z N : ℂ)‖ ≤
      ((1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.dowkerHalliwellRatio Ω Θ N‖) *
        (B.coarseGrainedDiagonalSum s N / Z N) := by
    filter_upwards [hZ] with N hZN
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZN.le,
      mul_div_assoc', div_le_div_iff_of_pos_right hZN]
    exact B.coarseGrainedDecoherence_defect_le s N
  have hprod_zero : Tendsto (fun N =>
      ((1 / 2 : ℝ) * ∑ Ω ∈ s, ∑ Θ ∈ s.erase Ω, ‖B.dowkerHalliwellRatio Ω Θ N‖) *
        (B.coarseGrainedDiagonalSum s N / Z N)) atTop (𝓝 0) := by
    simpa using hrel_zero.mul hdiag
  have hdiff_zero : Tendsto (fun N =>
      B.coarseGrainedDecoherence s N / (Z N : ℂ) -
        (B.coarseGrainedDiagonalSum s N : ℂ) / (Z N : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_zero
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdiff_bound)
  simpa using hdiff_zero.add hdiagC

end BranchStructure

end FiniteCoarseGraining

end Papers.arxiv_2609_37375
