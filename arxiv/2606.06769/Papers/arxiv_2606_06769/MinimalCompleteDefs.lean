module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769 (v2),
   https://arxiv.org/abs/2606.06769v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.Defs

/-!
# Definitions for Minimal Complete Classes (`sec:minimal`)

This module introduces maximality of e-variables and e-processes, complete and minimal complete
classes, the maximal affine parameter set `Λ_{Φ, S}^⋆` (`maxAffineParamSet`), and the
corresponding single-step and sequential maximal affine classes `ℰ_{Λ_{Φ, S}^⋆}` and
`ℰ_{Λ_{Φ, S}^⋆}^∞` from Section 5 (`sec:minimal`) of `arXiv:2606.06769v2`.

## Main declarations

- `Papers.arxiv_2606_06769.IsMaximalSingleEVar`,
  `Papers.arxiv_2606_06769.IsMaximalSeqEProcess`: maximal e-variables and e-processes.
- `Papers.arxiv_2606_06769.IsCompleteEVarClass`,
  `Papers.arxiv_2606_06769.IsMinimalCompleteEVarClass`,
  `Papers.arxiv_2606_06769.IsCompleteEProcClass`,
  `Papers.arxiv_2606_06769.IsMinimalCompleteEProcClass`: complete and minimal complete classes.
- `Papers.arxiv_2606_06769.maxAffineParamSet`,
  `Papers.arxiv_2606_06769.maxSingleAffineEVarClass`,
  `Papers.arxiv_2606_06769.IsMaxSeqAffineParam`,
  `Papers.arxiv_2606_06769.maxSeqAffineEProcessClass`: `Λ_{Φ, S}^⋆`, `ℰ_{Λ_{Φ, S}^⋆}`,
  `(Λ_{Φ, S}^⋆)^∞`, and `ℰ_{Λ_{Φ, S}^⋆}^∞`.

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Section 5 (`Minimal complete class`): maximality, minimal complete
  classes, `Λ_{Φ, S}^⋆`, `ℰ_{Λ_{Φ, S}^⋆}`, and `ℰ_{Λ_{Φ, S}^⋆}^∞`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_06769

section MaximalEVariablesAndProcesses

variable {X : Type*} [MeasurableSpace X]

/-- An e-variable `E` for `H` is maximal if no e-variable for `H` strictly majorizes `E` at
any point. -/
def IsMaximalSingleEVar (H : Set (Measure X)) (E : X → ℝ≥0∞) : Prop :=
  IsSingleEVar H E ∧ ∀ ⦃E' : X → ℝ≥0∞⦄, IsSingleEVar H E' → (∀ x, E x ≤ E' x) → E' = E

theorem isMaximalSingleEVar_iff {H : Set (Measure X)} {E : X → ℝ≥0∞} :
    IsMaximalSingleEVar H E ↔
      IsSingleEVar H E ∧ ∀ ⦃E' : X → ℝ≥0∞⦄, IsSingleEVar H E' → (∀ x, E x ≤ E' x) → E' = E :=
  Iff.rfl

theorem isMaximalSingleEVar_iff_not_strictlyMajorised {H : Set (Measure X)} {E : X → ℝ≥0∞} :
    IsMaximalSingleEVar H E ↔
      IsSingleEVar H E ∧
        ¬ ∃ E' : X → ℝ≥0∞, IsSingleEVar H E' ∧ (∀ x, E x ≤ E' x) ∧ ∃ x, E x < E' x := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, fun E' hE' hle ↦ ?_⟩⟩
  · rintro ⟨E', hE', hle, x, hlt⟩
    exact hlt.ne (congrFun (h.2 hE' hle) x).symm
  · ext x
    by_contra hne
    exact h.2 ⟨E', hE', hle, x, lt_of_le_of_ne (hle x) (Ne.symm hne)⟩

/-- An e-process `E` for `H` is maximal if no e-process for `H` strictly majorizes `E` at any
time and history. -/
def IsMaximalSeqEProcess (H : Set (Measure (ℕ → X)))
    (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) : Prop :=
  IsSeqEProcess H E ∧
    ∀ ⦃E' : (t : ℕ) → (Fin t → X) → ℝ≥0∞⦄, IsSeqEProcess H E' →
      (∀ (t : ℕ) (x : Fin t → X), E t x ≤ E' t x) → E' = E

theorem isMaximalSeqEProcess_iff {H : Set (Measure (ℕ → X))}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} :
    IsMaximalSeqEProcess H E ↔
      IsSeqEProcess H E ∧
        ∀ ⦃E' : (t : ℕ) → (Fin t → X) → ℝ≥0∞⦄, IsSeqEProcess H E' →
          (∀ (t : ℕ) (x : Fin t → X), E t x ≤ E' t x) → E' = E :=
  Iff.rfl

theorem isMaximalSeqEProcess_iff_not_strictlyMajorised {H : Set (Measure (ℕ → X))}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} :
    IsMaximalSeqEProcess H E ↔
      IsSeqEProcess H E ∧
        ¬ ∃ E' : (t : ℕ) → (Fin t → X) → ℝ≥0∞,
          IsSeqEProcess H E' ∧ (∀ t x, E t x ≤ E' t x) ∧ ∃ t x, E t x < E' t x := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, fun E' hE' hle ↦ ?_⟩⟩
  · rintro ⟨E', hE', hle, t, x, hlt⟩
    exact hlt.ne (congrFun (congrFun (h.2 hE' hle) t) x).symm
  · funext t x
    by_contra hne
    exact h.2 ⟨E', hE', hle, t, x, lt_of_le_of_ne (hle t x) (Ne.symm hne)⟩

end MaximalEVariablesAndProcesses

section MinimalCompleteClasses

variable {X : Type*} [MeasurableSpace X]

/-- A class `C` of single-step e-variables for `H` is complete if every element of `C` is valid
for `H` and every e-variable for `H` is pointwise majorized by some element of `C`. -/
def IsCompleteEVarClass (H : Set (Measure X)) (C : Set (X → ℝ≥0∞)) : Prop :=
  (∀ E ∈ C, IsSingleEVar H E) ∧ ∀ E, IsSingleEVar H E → ∃ hatE ∈ C, ∀ x, E x ≤ hatE x

theorem isCompleteEVarClass_iff {H : Set (Measure X)} {C : Set (X → ℝ≥0∞)} :
    IsCompleteEVarClass H C ↔
      (∀ E ∈ C, IsSingleEVar H E) ∧ ∀ E, IsSingleEVar H E → ∃ hatE ∈ C, ∀ x, E x ≤ hatE x :=
  Iff.rfl

/-- A complete class `C` of single-step e-variables is minimal complete if no strict subset of
`C` is complete. -/
def IsMinimalCompleteEVarClass (H : Set (Measure X)) (C : Set (X → ℝ≥0∞)) : Prop :=
  IsCompleteEVarClass H C ∧ ∀ C' ⊆ C, IsCompleteEVarClass H C' → C' = C

theorem isMinimalCompleteEVarClass_iff {H : Set (Measure X)} {C : Set (X → ℝ≥0∞)} :
    IsMinimalCompleteEVarClass H C ↔
      IsCompleteEVarClass H C ∧ ∀ C' ⊆ C, IsCompleteEVarClass H C' → C' = C :=
  Iff.rfl

theorem isMinimalCompleteEVarClass_of_forall_isMaximal {H : Set (Measure X)}
    {C : Set (X → ℝ≥0∞)} (hcomp : IsCompleteEVarClass H C)
    (hmax : ∀ E ∈ C, IsMaximalSingleEVar H E) :
    IsMinimalCompleteEVarClass H C := by
  refine ⟨hcomp, fun C' hsub hC' ↦ Set.Subset.antisymm hsub fun E hEC ↦ ?_⟩
  obtain ⟨hatE, hhatC', hle⟩ := hC'.2 E (hcomp.1 E hEC)
  obtain rfl := (hmax E hEC).2 (hC'.1 hatE hhatC') hle
  exact hhatC'

theorem IsMinimalCompleteEVarClass.isMaximal {H : Set (Measure X)} {C : Set (X → ℝ≥0∞)}
    (hmin : IsMinimalCompleteEVarClass H C) {E : X → ℝ≥0∞} (hEC : E ∈ C) :
    IsMaximalSingleEVar H E := by
  classical
  refine ⟨hmin.1.1 E hEC, fun E' hE' hle ↦ ?_⟩
  by_contra hne
  have hcomp_sdiff : IsCompleteEVarClass H (C \ {E}) := by
    refine ⟨fun F hF ↦ hmin.1.1 F hF.1, fun F hF ↦ ?_⟩
    obtain ⟨hatE, hhatC, hFle⟩ := hmin.1.2 F hF
    by_cases hEq : hatE = E
    · subst hEq
      obtain ⟨hatE', hhatC', hE'le⟩ := hmin.1.2 E' hE'
      refine ⟨hatE', ⟨hhatC', fun hEq' ↦ hne ?_⟩, fun x ↦ (hFle x).trans ((hle x).trans (hE'le x))⟩
      rw [hEq'] at hE'le
      ext x
      exact le_antisymm (hE'le x) (hle x)
    · exact ⟨hatE, ⟨hhatC, hEq⟩, hFle⟩
  have hEq_set := hmin.2 (C \ {E}) Set.sdiff_subset hcomp_sdiff
  have hmem : E ∈ C \ {E} := by rwa [hEq_set]
  exact hmem.2 rfl

theorem IsMinimalCompleteEVarClass.subset_of_isComplete {H : Set (Measure X)}
    {C C' : Set (X → ℝ≥0∞)} (hmin : IsMinimalCompleteEVarClass H C)
    (hC' : IsCompleteEVarClass H C') : C ⊆ C' := by
  intro E hEC
  obtain ⟨hatE, hhatC', hle⟩ := hC'.2 E (hmin.1.1 E hEC)
  obtain rfl := (hmin.isMaximal hEC).2 (hC'.1 hatE hhatC') hle
  exact hhatC'

theorem IsMinimalCompleteEVarClass.eq_setOf_isMaximal {H : Set (Measure X)}
    {C : Set (X → ℝ≥0∞)} (hmin : IsMinimalCompleteEVarClass H C) :
    C = {E | IsMaximalSingleEVar H E} := by
  ext E
  refine ⟨fun hEC ↦ hmin.isMaximal hEC, fun hmax ↦ ?_⟩
  obtain ⟨hatE, hhatC, hle⟩ := hmin.1.2 E hmax.1
  obtain rfl := hmax.2 (hmin.1.1 hatE hhatC) hle
  exact hhatC

/-- A class `C` of sequential e-processes for `H` is complete if every element of `C` is a valid
e-process for `H` and every e-process for `H` is pointwise majorized everywhere by some element
of `C`. -/
def IsCompleteEProcClass (H : Set (Measure (ℕ → X)))
    (C : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)) : Prop :=
  (∀ E ∈ C, IsSeqEProcess H E) ∧
    ∀ E, IsSeqEProcess H E → ∃ hatE ∈ C, ∀ (t : ℕ) (x : Fin t → X), E t x ≤ hatE t x

theorem isCompleteEProcClass_iff {H : Set (Measure (ℕ → X))}
    {C : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)} :
    IsCompleteEProcClass H C ↔
      (∀ E ∈ C, IsSeqEProcess H E) ∧
        ∀ E, IsSeqEProcess H E → ∃ hatE ∈ C, ∀ (t : ℕ) (x : Fin t → X), E t x ≤ hatE t x :=
  Iff.rfl

/-- A complete class `C` of sequential e-processes is minimal complete if no strict subset of `C`
is complete. -/
def IsMinimalCompleteEProcClass (H : Set (Measure (ℕ → X)))
    (C : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)) : Prop :=
  IsCompleteEProcClass H C ∧ ∀ C' ⊆ C, IsCompleteEProcClass H C' → C' = C

theorem isMinimalCompleteEProcClass_iff {H : Set (Measure (ℕ → X))}
    {C : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)} :
    IsMinimalCompleteEProcClass H C ↔
      IsCompleteEProcClass H C ∧ ∀ C' ⊆ C, IsCompleteEProcClass H C' → C' = C :=
  Iff.rfl

theorem isMinimalCompleteEProcClass_of_forall_isMaximal {H : Set (Measure (ℕ → X))}
    {C : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)} (hcomp : IsCompleteEProcClass H C)
    (hmax : ∀ E ∈ C, IsMaximalSeqEProcess H E) :
    IsMinimalCompleteEProcClass H C := by
  refine ⟨hcomp, fun C' hsub hC' ↦ Set.Subset.antisymm hsub fun E hEC ↦ ?_⟩
  obtain ⟨hatE, hhatC', hle⟩ := hC'.2 E (hcomp.1 E hEC)
  obtain rfl := (hmax E hEC).2 (hC'.1 hatE hhatC') hle
  exact hhatC'

theorem IsMinimalCompleteEProcClass.isMaximal {H : Set (Measure (ℕ → X))}
    {C : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)} (hmin : IsMinimalCompleteEProcClass H C)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hEC : E ∈ C) :
    IsMaximalSeqEProcess H E := by
  classical
  refine ⟨hmin.1.1 E hEC, fun E' hE' hle ↦ ?_⟩
  by_contra hne
  have hcomp_sdiff : IsCompleteEProcClass H (C \ {E}) := by
    refine ⟨fun F hF ↦ hmin.1.1 F hF.1, fun F hF ↦ ?_⟩
    obtain ⟨hatE, hhatC, hFle⟩ := hmin.1.2 F hF
    by_cases hEq : hatE = E
    · subst hEq
      obtain ⟨hatE', hhatC', hE'le⟩ := hmin.1.2 E' hE'
      refine ⟨hatE', ⟨hhatC', fun hEq' ↦ hne ?_⟩,
        fun t x ↦ (hFle t x).trans ((hle t x).trans (hE'le t x))⟩
      rw [hEq'] at hE'le
      funext t x
      exact le_antisymm (hE'le t x) (hle t x)
    · exact ⟨hatE, ⟨hhatC, hEq⟩, hFle⟩
  have hEq_set := hmin.2 (C \ {E}) Set.sdiff_subset hcomp_sdiff
  have hmem : E ∈ C \ {E} := by rwa [hEq_set]
  exact hmem.2 rfl

theorem IsMinimalCompleteEProcClass.subset_of_isComplete {H : Set (Measure (ℕ → X))}
    {C C' : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)} (hmin : IsMinimalCompleteEProcClass H C)
    (hC' : IsCompleteEProcClass H C') : C ⊆ C' := by
  intro E hEC
  obtain ⟨hatE, hhatC', hle⟩ := hC'.2 E (hmin.1.1 E hEC)
  obtain rfl := (hmin.isMaximal hEC).2 (hC'.1 hatE hhatC') hle
  exact hhatC'

theorem IsMinimalCompleteEProcClass.eq_setOf_isMaximal {H : Set (Measure (ℕ → X))}
    {C : Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞)} (hmin : IsMinimalCompleteEProcClass H C) :
    C = {E | IsMaximalSeqEProcess H E} := by
  ext E
  refine ⟨fun hEC ↦ hmin.isMaximal hEC, fun hmax ↦ ?_⟩
  obtain ⟨hatE, hhatC, hle⟩ := hmin.1.2 E hmax.1
  obtain rfl := hmax.2 (hmin.1.1 hatE hhatC) hle
  exact hhatC

end MinimalCompleteClasses

section MaximalAffineParameters

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Maximal affine parameter set `Λ_{Φ, S}^⋆ = {λ ∈ Λ_{Φ, S} | e_λ is maximal for ℋ_{Φ, S}}`. -/
def maxAffineParamSet (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {lam ∈ affineParamSet Phi S | IsMaximalSingleEVar (singleHyp Phi S) (singleAffineEVar Phi S lam)}

theorem mem_maxAffineParamSet_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam : Fin m → ℝ} :
    lam ∈ maxAffineParamSet Phi S ↔
      lam ∈ affineParamSet Phi S ∧
        IsMaximalSingleEVar (singleHyp Phi S) (singleAffineEVar Phi S lam) := by
  exact Iff.rfl

theorem maxAffineParamSet_subset_affineParamSet (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    maxAffineParamSet Phi S ⊆ affineParamSet Phi S :=
  fun _ h ↦ (mem_maxAffineParamSet_iff.mp h).1

/-- Class `ℰ_{Λ_{Φ, S}^⋆}` of maximal single-step affine e-variables. -/
def maxSingleAffineEVarClass (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set (X → ℝ≥0∞) :=
  {E | ∃ lam ∈ maxAffineParamSet Phi S, E = singleAffineEVar Phi S lam}

theorem mem_maxSingleAffineEVarClass_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {E : X → ℝ≥0∞} :
    E ∈ maxSingleAffineEVarClass Phi S ↔
      ∃ lam ∈ maxAffineParamSet Phi S, E = singleAffineEVar Phi S lam := by
  exact Iff.rfl

theorem maxSingleAffineEVarClass_subset_singleAffineEVarClass (Phi : X → Fin m → ℝ)
    (S : Set (Fin m → ℝ)) :
    maxSingleAffineEVarClass Phi S ⊆ singleAffineEVarClass Phi S := by
  rintro E hE
  obtain ⟨lam, hlam, rfl⟩ := mem_maxSingleAffineEVarClass_iff.mp hE
  exact mem_singleAffineEVarClass_iff.mpr ⟨lam, maxAffineParamSet_subset_affineParamSet _ _ hlam,
    rfl⟩

/-- Predictable maximal affine parameter sequence `λ^∞` taking values in `Λ_{Φ, S}^⋆` on
`𝒳_{Φ, S}^t`. -/
def IsMaxSeqAffineParam (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) : Prop :=
  ∀ t : ℕ, Measurable (lam t) ∧ ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ maxAffineParamSet Phi S

theorem isMaxSeqAffineParam_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} :
    IsMaxSeqAffineParam Phi S lam ↔
      ∀ t : ℕ, Measurable (lam t) ∧
        ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ maxAffineParamSet Phi S := by
  exact Iff.rfl

theorem IsMaxSeqAffineParam.isSeqAffineParam {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} (hlam : IsMaxSeqAffineParam Phi S lam) :
    IsSeqAffineParam Phi S lam :=
  isSeqAffineParam_iff.mpr fun t ↦
    ⟨((isMaxSeqAffineParam_iff.mp hlam) t).1,
      fun x hx ↦ maxAffineParamSet_subset_affineParamSet _ _
        (((isMaxSeqAffineParam_iff.mp hlam) t).2 x hx)⟩

/-- Class `ℰ_{Λ_{Φ, S}^⋆}^∞` of predictable products of maximal affine e-variables. -/
def maxSeqAffineEProcessClass (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞) :=
  {E | ∃ lam, IsMaxSeqAffineParam Phi S lam ∧ E = seqAffineProcess Phi S lam}

theorem mem_maxSeqAffineEProcessClass_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} :
    E ∈ maxSeqAffineEProcessClass Phi S ↔
      ∃ lam, IsMaxSeqAffineParam Phi S lam ∧ E = seqAffineProcess Phi S lam := by
  exact Iff.rfl

theorem maxSeqAffineEProcessClass_subset_seqAffineEProcessClass (Phi : X → Fin m → ℝ)
    (S : Set (Fin m → ℝ)) :
    maxSeqAffineEProcessClass Phi S ⊆ seqAffineEProcessClass Phi S := by
  rintro E hE
  obtain ⟨lam, hlam, rfl⟩ := mem_maxSeqAffineEProcessClass_iff.mp hE
  exact mem_seqAffineEProcessClass_iff.mpr ⟨lam, hlam.isSeqAffineParam, rfl⟩

end MaximalAffineParameters

end Papers.arxiv_2606_06769
