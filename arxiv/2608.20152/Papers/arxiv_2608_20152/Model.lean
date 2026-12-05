module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.ProductMeasure

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The Generalized Random Access Problem for Linear Codes: Model and Geometric Formulation

Formalizes under standard Lean axioms the foundational model, sampling space, extremal
parameters, systematic encoders, and projective-geometric formulation of the generalized random
access problem for linear codes from Sections 2 and 2.1 of Gruica, Petrillo, and Zullo
(`arXiv:2608.20152v1`).

## Main declarations

- **Recovering sets, sampling model, and extremal parameters** (Section 2):
  `IsRecoveringSet`, `observedSet`, `uniformFinMeasure`, `samplingMeasure`,
  `recoveryTimeENat`, `recoveryTime`, `expectedRecoveryTime`, `maxExpectedRecoveryTime`,
  `avgExpectedRecoveryTime`, `extremalMaxRecoveryTime`, `extremalAvgRecoveryTime`,
  `alphaCount`, and `IsSystematic`.
- **Projective geometric formulation** (Section 2.1):
  `fundamentalPoint`, `fundamentalPointSet`, `projSystemOfCols`, `generatorMatrixOfProjSystem`,
  `IsProjRecoveringSet`, `projAlphaCount`, `projRecoveryTimeENat`, `expectedProjRecoveryTime`,
  `maxExpectedProjRecoveryTime`, `avgExpectedProjRecoveryTime`, the matrix-to-projective
  correspondence theorems, and column-scaling invariance.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 2: `IsRecoveringSet`, `observedSet`, `uniformFinMeasure`,
    `samplingMeasure`, `recoveryTimeENat`, `recoveryTime`, `expectedRecoveryTime`,
    `maxExpectedRecoveryTime`, `avgExpectedRecoveryTime`, `extremalMaxRecoveryTime`,
    `extremalAvgRecoveryTime`, `alphaCount`,
    `IsSystematic`.
  - Section 2.1: `fundamentalPoint`,
    `fundamentalPointSet`, `projSystemOfCols`, `generatorMatrixOfProjSystem`,
    `IsProjRecoveringSet`, `projAlphaCount`, `projRecoveryTimeENat`, `expectedProjRecoveryTime`,
    `maxExpectedProjRecoveryTime`, `avgExpectedProjRecoveryTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Section 2: Generalized Random Access Model -/

section RecoveringSets
variable {F : Type*} [Field F] {k n : ℕ}

/-- A subset `S` of columns of `G` is `I`-recovering if `{e_i : i ∈ I}` lies in `span(G_S)`. -/
def IsRecoveringSet (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, Pi.single i (1 : F) ∈ Submodule.span F (G.col '' (S : Set (Fin n)))

/-- Definitional characterization of `IsRecoveringSet`. -/
theorem isRecoveringSet_def (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    (S : Finset (Fin n)) : IsRecoveringSet G I S ↔
      ∀ i ∈ I, Pi.single i (1 : F) ∈ Submodule.span F (G.col '' (S : Set (Fin n))) := Iff.rfl

/-- Simp and grind characterization of `IsRecoveringSet`. -/
@[simp, grind =] theorem isRecoveringSet_iff (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    (S : Finset (Fin n)) : IsRecoveringSet G I S ↔
      ∀ i ∈ I, Pi.single i (1 : F) ∈ Submodule.span F (G.col '' (S : Set (Fin n))) := Iff.rfl

/-- `S` is `I`-recovering iff the span of `{e_i : i ∈ I}` is contained in `span(G_S)`. -/
theorem isRecoveringSet_iff_span_le (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    (S : Finset (Fin n)) : IsRecoveringSet G I S ↔
      Submodule.span F ((fun i : Fin k ↦ Pi.single i (1 : F)) '' (I : Set (Fin k))) ≤
        Submodule.span F (G.col '' (S : Set (Fin n))) := by
  rw [isRecoveringSet_iff, Submodule.span_le, Set.image_subset_iff]; rfl

/-- Enlarging `S` preserves the `I`-recovering property. -/
theorem IsRecoveringSet.mono {G : Matrix (Fin k) (Fin n) F} {I : Finset (Fin k)}
    {S T : Finset (Fin n)} (hS : IsRecoveringSet G I S) (hST : S ⊆ T) :
    IsRecoveringSet G I T := fun i hi ↦
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST)) (hS i hi)

/-- Shrinking `I` preserves the recovering property. -/
theorem IsRecoveringSet.anti_left {G : Matrix (Fin k) (Fin n) F} {I J : Finset (Fin k)}
    {S : Finset (Fin n)} (hJ : IsRecoveringSet G J S) (hIJ : I ⊆ J) :
    IsRecoveringSet G I S := fun i hi ↦ hJ i (hIJ hi)

/-- Every column subset recovers `∅`. -/
theorem isRecoveringSet_empty_left (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    IsRecoveringSet G ∅ S := fun _ hi ↦ (Finset.notMem_empty _ hi).elim

/-- The empty column subset never recovers a nonempty coordinate set `I`. -/
theorem not_isRecoveringSet_empty_right (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} (hI : I.Nonempty) : ¬ IsRecoveringSet G I ∅ := by
  intro h; obtain ⟨i, hi⟩ := hI; have hmem := h i hi
  simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
  have h1 : (Pi.single i (1 : F) : Fin k → F) i = 0 := by rw [hmem, Pi.zero_apply]
  simp at h1

/-- If `G.rank = k`, then `Finset.univ` is `I`-recovering. -/
theorem isRecoveringSet_univ_of_rank_eq (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (I : Finset (Fin k)) : IsRecoveringSet G I Finset.univ := by
  have hspan : Submodule.span F (Set.range G.col) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← Matrix.rank_eq_finrank_span_cols, hG, Module.finrank_fin_fun])
  intro i _; rw [Finset.coe_univ, Set.image_univ, hspan]; exact Submodule.mem_top

/-- If `G.rank = k`, there exists an `I`-recovering set of size `≤ G.rank`. -/
theorem exists_isRecoveringSet_card_le_rank (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) (hG : G.rank = k) :
    ∃ S : Finset (Fin n), IsRecoveringSet G I S ∧ S.card ≤ G.rank := by
  classical
  let P : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ IsRecoveringSet G I S
  obtain ⟨S, hSP, hmin⟩ := Finset.exists_min_image P Finset.card ⟨Finset.univ,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isRecoveringSet_univ_of_rank_eq G hG I⟩⟩
  have hS : IsRecoveringSet G I S := (Finset.mem_filter.mp hSP).2
  refine ⟨S, hS, ?_⟩
  have hli : LinearIndepOn F G.col (S : Set (Fin n)) := by
    rw [linearIndepOn_iff_notMem_span]; intro j hj hmem
    have himg : G.col '' (S : Set (Fin n)) =
        insert (G.col j) (G.col '' ((S.erase j : Finset (Fin n)) : Set (Fin n))) := by
      rw [← Set.image_insert_eq, Finset.coe_erase, Set.insert_sdiff_self_of_mem hj]
    have hspan : Submodule.span F (G.col '' (S : Set (Fin n))) =
        Submodule.span F (G.col '' ((S.erase j : Finset (Fin n)) : Set (Fin n))) := by
      rw [himg]; exact Submodule.span_insert_eq_span (by simpa [Finset.coe_erase] using hmem)
    exact (Finset.card_erase_lt_of_mem hj).not_ge (hmin (S.erase j) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [isRecoveringSet_iff, ← hspan]; exact hS⟩))
  have hrng : Set.range (fun x : S ↦ G.col x.1) = G.col '' (S : Set (Fin n)) := by ext v; simp
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = Module.finrank F (Submodule.span F (Set.range fun x : S ↦ G.col x.1)) :=
        linearIndependent_iff_card_eq_finrank_span.mp hli
    _ = Module.finrank F (Submodule.span F (G.col '' (S : Set (Fin n)))) := by rw [hrng]
    _ ≤ Module.finrank F (Submodule.span F (Set.range G.col)) :=
        Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))
    _ = G.rank := (Matrix.rank_eq_finrank_span_cols G).symm

end RecoveringSets

section ObservedAndSampling

/-- The set of distinct column indices observed in the first `r` queries along `ω`. -/
def observedSet {n : ℕ} (ω : ℕ → Fin n) (r : ℕ) : Finset (Fin n) := (Finset.range r).image ω

/-- Definitional unfolding of `observedSet`. -/
theorem observedSet_def {n : ℕ} (ω : ℕ → Fin n) (r : ℕ) :
    observedSet ω r = (Finset.range r).image ω := rfl

/-- After zero queries, no columns have been observed. -/
@[simp] theorem observedSet_zero {n : ℕ} (ω : ℕ → Fin n) : observedSet ω 0 = ∅ := by
  simp [observedSet_def]

/-- Query `r + 1` inserts `ω r` into `observedSet ω r`. -/
theorem observedSet_succ {n : ℕ} (ω : ℕ → Fin n) (r : ℕ) :
    observedSet ω (r + 1) = insert (ω r) (observedSet ω r) := by
  rw [observedSet_def, Finset.range_add_one, Finset.image_insert, observedSet_def]

/-- `observedSet ω r` is monotone in `r`. -/
theorem observedSet_mono {n : ℕ} (ω : ℕ → Fin n) {r s : ℕ} (hrs : r ≤ s) :
    observedSet ω r ⊆ observedSet ω s := Finset.image_subset_image (Finset.range_mono hrs)

/-- The uniform probability measure on `Fin n`. -/
noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (n : ℕ) :
    uniformFinMeasure n = (n : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- The i.i.d. uniform sampling measure on infinite sequences `ℕ → Fin n`. -/
noncomputable def samplingMeasure (n : ℕ) : Measure (ℕ → Fin n) :=
  Measure.infinitePi (fun _ ↦ uniformFinMeasure n)

/-- Definitional unfolding of `samplingMeasure`. -/
theorem samplingMeasure_def (n : ℕ) :
    samplingMeasure n = Measure.infinitePi (fun _ ↦ uniformFinMeasure n) := rfl

/-- For `0 < n`, `uniformFinMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformFinMeasure n) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]

/-- For `0 < n`, `samplingMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_samplingMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (samplingMeasure n) := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (uniformFinMeasure n) :=
    fun _ ↦ isProbabilityMeasure_uniformFinMeasure hn
  rw [samplingMeasure_def]; infer_instance

end ObservedAndSampling

section RecoveryTimeAndExpectation
variable {F : Type*} [Field F] {k n : ℕ}

/-- The generalized random access variable `τ_I(G)` valued in `ℕ∞`. -/
noncomputable def recoveryTimeENat (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) (ω : ℕ → Fin n) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : IsRecoveringSet G I (observedSet ω r)), (r : ℕ∞)

/-- Definitional unfolding of `recoveryTimeENat`. -/
theorem recoveryTimeENat_def (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (ω : ℕ → Fin n) :
    recoveryTimeENat G I ω =
      ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : IsRecoveringSet G I (observedSet ω r)), (r : ℕ∞) := rfl

/-- The natural-number-valued generalized random access variable
`(recoveryTimeENat G I ω).toNat`. -/
noncomputable def recoveryTime (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) (ω : ℕ → Fin n) : ℕ := (recoveryTimeENat G I ω).toNat

/-- Definitional unfolding of `recoveryTime`. -/
theorem recoveryTime_def (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (ω : ℕ → Fin n) :
    recoveryTime G I ω = (recoveryTimeENat G I ω).toNat := rfl

/-- `1 ≤ recoveryTimeENat G I ω` unconditionally. -/
theorem one_le_recoveryTimeENat (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) (ω : ℕ → Fin n) : 1 ≤ recoveryTimeENat G I ω := by
  rw [recoveryTimeENat_def]
  exact le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun _ ↦ Nat.cast_le.mpr hr

/-- For nonempty `I` and all `r : ℕ`, `r + 1 ≤ τ_I(G)(ω)` iff `observedSet ω r` is not
`I`-recovering. -/
theorem succ_le_recoveryTimeENat_iff_not_isRecoveringSet (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} (hI : I.Nonempty) (ω : ℕ → Fin n) (r : ℕ) :
    ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω ↔
      ¬ IsRecoveringSet G I (observedSet ω r) := by
  constructor
  · intro hle hrec
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [observedSet_zero] at hrec; exact not_isRecoveringSet_empty_right G hI hrec
    · have hle' : recoveryTimeENat G I ω ≤ (r : ℕ∞) := by
        rw [recoveryTimeENat_def]
        exact iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le hrec le_rfl))
      have hnat : r + 1 ≤ r := Nat.cast_le.mp (hle.trans hle'); omega
  · intro hnot; rw [recoveryTimeENat_def]
    refine le_iInf fun s ↦ le_iInf fun _ ↦ le_iInf fun hrec ↦ Nat.cast_le.mpr ?_
    by_contra hle; exact hnot (hrec.mono (observedSet_mono ω (Nat.le_of_not_lt hle)))

private lemma measurable_observedSet (n r : ℕ) :
    Measurable (fun ω : ℕ → Fin n ↦ observedSet ω r) := by
  induction r with
  | zero => simp only [observedSet_zero]; exact measurable_const
  | succ r ih =>
    simp_rw [observedSet_succ]
    exact (measurable_of_finite (fun p : Fin n × Finset (Fin n) ↦ insert p.1 p.2)).comp
      ((measurable_pi_apply r).prodMk ih)

/-- `ω ↦ recoveryTimeENat G I ω` is measurable. -/
theorem measurable_recoveryTimeENat (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) :
    Measurable (recoveryTimeENat G I) := by
  rw [ENat.measurable_iff]; intro m
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have hconst : recoveryTimeENat G ∅ = fun _ ↦ (1 : ℕ∞) := funext fun ω ↦ le_antisymm
      (by rw [recoveryTimeENat_def]; exact iInf_le_of_le 1 (iInf_le_of_le le_rfl
        (iInf_le_of_le (isRecoveringSet_empty_left G _) le_rfl))) (one_le_recoveryTimeENat G ∅ ω)
    rw [hconst]; exact measurable_const (measurableSet_singleton _)
  · cases m with
    | zero =>
      have hemp : (recoveryTimeENat G I) ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, Nat.cast_zero]
        have h1 := one_le_recoveryTimeENat G I ω
        intro h0; rw [h0] at h1; exact absurd h1 (by decide)
      rw [hemp]; exact MeasurableSet.empty
    | succ m =>
      have heq : (recoveryTimeENat G I) ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
          {ω | ¬ IsRecoveringSet G I (observedSet ω m)} ∩
            {ω | IsRecoveringSet G I (observedSet ω (m + 1))} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, ← succ_le_recoveryTimeENat_iff_not_isRecoveringSet G hI ω m]
        constructor
        · intro h; refine ⟨h.symm.le, ?_⟩; by_contra hnot
          have h2 := (succ_le_recoveryTimeENat_iff_not_isRecoveringSet G hI ω (m + 1)).mpr hnot
          rw [h] at h2; exact absurd (Nat.cast_le.mp h2) (by omega)
        · rintro ⟨h1, h2⟩
          have hlt : recoveryTimeENat G I ω < ((m + 2 : ℕ) : ℕ∞) := by
            by_contra hle; exact absurd h2
              ((succ_le_recoveryTimeENat_iff_not_isRecoveringSet G hI ω (m + 1)).mp (not_lt.mp hle))
          refine le_antisymm ?_ h1
          cases hτ : recoveryTimeENat G I ω with
          | top => rw [hτ] at hlt; simp at hlt
          | coe t => rw [hτ] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
      rw [heq]
      exact (({S : Finset (Fin n) | ¬ IsRecoveringSet G I S}.toFinite.measurableSet).preimage
        (measurable_observedSet n m)).inter
        (({S : Finset (Fin n) | IsRecoveringSet G I S}.toFinite.measurableSet).preimage
          (measurable_observedSet n (m + 1)))

/-- Pointwise monotonicity of `recoveryTimeENat` in `I`. -/
theorem recoveryTimeENat_anti_left (G : Matrix (Fin k) (Fin n) F)
    {I J : Finset (Fin k)} (hIJ : I ⊆ J) (ω : ℕ → Fin n) :
    recoveryTimeENat G I ω ≤ recoveryTimeENat G J ω := by
  rw [recoveryTimeENat_def, recoveryTimeENat_def]
  exact le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hrec ↦
    iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le (hrec.anti_left hIJ) le_rfl))

/-- For nonempty `I`, `τ_I(G)` is the pointwise supremum of `τ_{i}(G)` over `i ∈ I`. -/
theorem recoveryTimeENat_eq_sup_singleton (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} (hI : I.Nonempty) (ω : ℕ → Fin n) :
    recoveryTimeENat G I ω = I.sup (fun i ↦ recoveryTimeENat G {i} ω) := by
  refine le_antisymm ?_ (Finset.sup_le fun i hi ↦
    recoveryTimeENat_anti_left G (Finset.singleton_subset_iff.mpr hi) ω)
  by_cases htop : ∃ i ∈ I, recoveryTimeENat G {i} ω = ⊤
  · obtain ⟨i, hi, hitop⟩ := htop
    have hsup : I.sup (fun j ↦ recoveryTimeENat G {j} ω) = ⊤ :=
      top_unique (hitop ▸ Finset.le_sup (f := fun j ↦ recoveryTimeENat G {j} ω) hi)
    rw [hsup]; exact le_top
  · push Not at htop
    have hspec : ∀ i ∈ I, ∃ r : ℕ, 1 ≤ r ∧ IsRecoveringSet G {i} (observedSet ω r) ∧
        (r : ℕ∞) = recoveryTimeENat G {i} ω := by
      intro i hi
      refine ⟨(recoveryTimeENat G {i} ω).toNat, ?_, ?_, ENat.natCast_toNat (htop i hi)⟩
      · have h1 := one_le_recoveryTimeENat G {i} ω
        rw [← ENat.natCast_toNat (htop i hi)] at h1; exact Nat.cast_le.mp h1
      · by_contra hnot
        have hsucc := (succ_le_recoveryTimeENat_iff_not_isRecoveringSet G
          (Finset.singleton_nonempty i) ω (recoveryTimeENat G {i} ω).toNat).mpr hnot
        nth_rw 2 [← ENat.natCast_toNat (htop i hi)] at hsucc
        have hlt := Nat.cast_le.mp hsucc; omega
    choose r hr1 hrrec hreq using hspec
    let R : ℕ := I.attach.sup' (Finset.attach_nonempty_iff.mpr hI) (fun x ↦ r x.1 x.2)
    have hR_ge : ∀ i (hi : i ∈ I), r i hi ≤ R := fun i hi ↦
      Finset.le_sup' (fun x : I ↦ r x.1 x.2) (Finset.mem_attach I ⟨i, hi⟩)
    have ⟨i₀, hi₀⟩ := hI
    have hR1 : 1 ≤ R := (hr1 i₀ hi₀).trans (hR_ge i₀ hi₀)
    have hRrec : IsRecoveringSet G I (observedSet ω R) := fun i hi ↦
      (hrrec i hi).mono (observedSet_mono ω (hR_ge i hi)) i (Finset.mem_singleton_self i)
    have hleR : recoveryTimeENat G I ω ≤ (R : ℕ∞) := by
      rw [recoveryTimeENat_def]
      exact iInf_le_of_le R (iInf_le_of_le hR1 (iInf_le_of_le hRrec le_rfl))
    obtain ⟨x, _, hRx⟩ := Finset.exists_mem_eq_sup'
      (Finset.attach_nonempty_iff.mpr hI) (fun y : I ↦ r y.1 y.2)
    have hReq : R = r x.1 x.2 := hRx
    refine hleR.trans ?_; rw [hReq, hreq x.1 x.2]
    exact Finset.le_sup (f := fun j ↦ recoveryTimeENat G {j} ω) x.2

/-- The expected generalized random access time `𝔼[τ_I(G)]`. -/
noncomputable def expectedRecoveryTime (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) : ℝ :=
  (∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n)).toReal

/-- Definitional unfolding of `expectedRecoveryTime`. -/
theorem expectedRecoveryTime_def (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) :
    expectedRecoveryTime G I =
      (∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n)).toReal := rfl

/-- Worst-case expected recovery time `T_max^{(m)}(G)` over `m`-subsets of `[k]`. -/
noncomputable def maxExpectedRecoveryTime (G : Matrix (Fin k) (Fin n) F) (m : ℕ) : ℝ :=
  sSup ((fun I ↦ expectedRecoveryTime G I) ''
    (Finset.powersetCard m (Finset.univ : Finset (Fin k)) : Set (Finset (Fin k))))

/-- Definitional unfolding of `maxExpectedRecoveryTime`. -/
theorem maxExpectedRecoveryTime_def (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    maxExpectedRecoveryTime G m = sSup ((fun I ↦ expectedRecoveryTime G I) ''
      (Finset.powersetCard m (Finset.univ : Finset (Fin k)) : Set (Finset (Fin k)))) := rfl

/-- For `I.card = m`, `expectedRecoveryTime G I ≤ maxExpectedRecoveryTime G m`. -/
theorem expectedRecoveryTime_le_maxExpectedRecoveryTime (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} {m : ℕ} (hI : I.card = m) :
    expectedRecoveryTime G I ≤ maxExpectedRecoveryTime G m :=
  le_csSup ((Finset.finite_toSet _).image _).bddAbove
    ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩, rfl⟩

/-- Upper bound criterion for `maxExpectedRecoveryTime G m` when `m ≤ k`. -/
theorem maxExpectedRecoveryTime_le (G : Matrix (Fin k) (Fin n) F) {m : ℕ} (hm : m ≤ k) {c : ℝ}
    (hc : ∀ I : Finset (Fin k), I.card = m → expectedRecoveryTime G I ≤ c) :
    maxExpectedRecoveryTime G m ≤ c := by
  rw [maxExpectedRecoveryTime_def]
  have hpos : 0 < ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos hm
  obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp hpos
  refine csSup_le ⟨expectedRecoveryTime G I₀, I₀, hI₀, rfl⟩ ?_
  rintro _ ⟨I, hI, rfl⟩; exact hc I (Finset.mem_powersetCard.mp hI).2

/-- Worst-case expected recovery time is nonnegative. -/
theorem maxExpectedRecoveryTime_nonneg (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    0 ≤ maxExpectedRecoveryTime G m := by
  rcases le_or_gt m k with hm | hm
  · have hpos : 0 < ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos hm
    obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp hpos
    exact ENNReal.toReal_nonneg.trans
      (expectedRecoveryTime_le_maxExpectedRecoveryTime G (Finset.mem_powersetCard.mp hI₀).2)
  · rw [maxExpectedRecoveryTime_def, (Finset.powersetCard_eq_empty).mpr (by simpa using hm),
      Finset.coe_empty, Set.image_empty, Real.sSup_empty]

/-- Average expected recovery time `T_avg^{(m)}(G)` over `m`-subsets of `[k]`. -/
noncomputable def avgExpectedRecoveryTime (G : Matrix (Fin k) (Fin n) F) (m : ℕ) : ℝ :=
  (∑ I ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)), expectedRecoveryTime G I) /
    (k.choose m : ℝ)

/-- Definitional unfolding of `avgExpectedRecoveryTime`. -/
theorem avgExpectedRecoveryTime_def (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    avgExpectedRecoveryTime G m =
      (∑ I ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)), expectedRecoveryTime G I) /
        (k.choose m : ℝ) := rfl

/-- Average expected recovery time is at most worst-case expected recovery time. -/
theorem avgExpectedRecoveryTime_le_maxExpectedRecoveryTime (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    avgExpectedRecoveryTime G m ≤ maxExpectedRecoveryTime G m := by
  rw [avgExpectedRecoveryTime_def]
  rcases le_or_gt m k with hm | hm
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hm))]
    have hsum : ∑ I ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)),
        expectedRecoveryTime G I ≤ ∑ _I ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)),
        maxExpectedRecoveryTime G m := Finset.sum_le_sum fun I hI ↦
      expectedRecoveryTime_le_maxExpectedRecoveryTime G (Finset.mem_powersetCard.mp hI).2
    refine hsum.trans_eq ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  · rw [(Finset.powersetCard_eq_empty).mpr (by simpa using hm), Finset.sum_empty, zero_div]
    exact maxExpectedRecoveryTime_nonneg G m

end RecoveryTimeAndExpectation

section ExtremalParameters

/-- The extremal worst-case expected recovery time `T_F^{max}(n, k, m)`. -/
noncomputable def extremalMaxRecoveryTime (F : Type*) [Field F] (n k m : ℕ) : ℝ :=
  sInf { t : ℝ | ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k ∧ t = maxExpectedRecoveryTime G m }

/-- Definitional unfolding of `extremalMaxRecoveryTime`. -/
theorem extremalMaxRecoveryTime_def (F : Type*) [Field F] (n k m : ℕ) :
    extremalMaxRecoveryTime F n k m = sInf { t : ℝ | ∃ G : Matrix (Fin k) (Fin n) F,
      G.rank = k ∧ t = maxExpectedRecoveryTime G m } := rfl

/-- The extremal average expected recovery time `T_F^{avg}(n, k, m)`. -/
noncomputable def extremalAvgRecoveryTime (F : Type*) [Field F] (n k m : ℕ) : ℝ :=
  sInf { t : ℝ | ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k ∧ t = avgExpectedRecoveryTime G m }

/-- Definitional unfolding of `extremalAvgRecoveryTime`. -/
theorem extremalAvgRecoveryTime_def (F : Type*) [Field F] (n k m : ℕ) :
    extremalAvgRecoveryTime F n k m = sInf { t : ℝ | ∃ G : Matrix (Fin k) (Fin n) F,
      G.rank = k ∧ t = avgExpectedRecoveryTime G m } := rfl

/-- Whenever `k ≤ n`, there exists a `k × n` matrix over `F` of rank `k`. -/
theorem exists_rank_eq_of_le (F : Type*) [Field F] {k n : ℕ} (hk : k ≤ n) :
    ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k := by
  classical
  let G : Matrix (Fin k) (Fin n) F :=
    Matrix.of fun (i : Fin k) (j : Fin n) ↦ if (j : ℕ) = i then (1 : F) else 0
  refine ⟨G, le_antisymm (Matrix.rank_le_height G) ?_⟩
  have hsub : G.submatrix id (Fin.castLE hk) = 1 := by
    ext i j; simp [G, Matrix.one_apply, Fin.ext_iff, eq_comm]
  calc k = (1 : Matrix (Fin k) (Fin k) F).rank := by simp
    _ = (G.submatrix id (Fin.castLE hk)).rank := by rw [hsub]
    _ ≤ G.rank := Matrix.rank_submatrix_le G id (Fin.castLE hk)

/-- Any rank-`k` matrix upper-bounds `extremalMaxRecoveryTime F n k m`. -/
theorem extremalMaxRecoveryTime_le {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) (m : ℕ) :
    extremalMaxRecoveryTime F n k m ≤ maxExpectedRecoveryTime G m := by
  rw [extremalMaxRecoveryTime_def]
  exact csInf_le ⟨0, fun _ ⟨G', _, ht⟩ ↦ ht ▸ maxExpectedRecoveryTime_nonneg G' m⟩ ⟨G, hG, rfl⟩

/-- Lower bound criterion for `extremalMaxRecoveryTime F n k m` when `k ≤ n`. -/
theorem le_extremalMaxRecoveryTime (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) (m : ℕ) {c : ℝ}
    (hc : ∀ G : Matrix (Fin k) (Fin n) F, G.rank = k → c ≤ maxExpectedRecoveryTime G m) :
    c ≤ extremalMaxRecoveryTime F n k m := by
  rw [extremalMaxRecoveryTime_def]; obtain ⟨G₀, hG₀⟩ := exists_rank_eq_of_le F hk
  exact le_csInf ⟨maxExpectedRecoveryTime G₀ m, G₀, hG₀, rfl⟩ (fun _ ⟨G, hG, ht⟩ ↦ ht ▸ hc G hG)

/-- Any rank-`k` matrix upper-bounds `extremalAvgRecoveryTime F n k m`. -/
theorem extremalAvgRecoveryTime_le {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) (m : ℕ) :
    extremalAvgRecoveryTime F n k m ≤ avgExpectedRecoveryTime G m := by
  rw [extremalAvgRecoveryTime_def]
  refine csInf_le ⟨0, fun _ ⟨G', _, ht⟩ ↦ ht ▸ div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _)⟩ ⟨G, hG, rfl⟩

/-- Lower bound criterion for `extremalAvgRecoveryTime F n k m` when `k ≤ n`. -/
theorem le_extremalAvgRecoveryTime (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) (m : ℕ) {c : ℝ}
    (hc : ∀ G : Matrix (Fin k) (Fin n) F, G.rank = k → c ≤ avgExpectedRecoveryTime G m) :
    c ≤ extremalAvgRecoveryTime F n k m := by
  rw [extremalAvgRecoveryTime_def]; obtain ⟨G₀, hG₀⟩ := exists_rank_eq_of_le F hk
  exact le_csInf ⟨avgExpectedRecoveryTime G₀ m, G₀, hG₀, rfl⟩ (fun _ ⟨G, hG, ht⟩ ↦ ht ▸ hc G hG)

/-- For `k ≤ n`, `extremalAvgRecoveryTime F n k m ≤ extremalMaxRecoveryTime F n k m`. -/
theorem extremalAvgRecoveryTime_le_extremalMaxRecoveryTime
    (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) (m : ℕ) :
    extremalAvgRecoveryTime F n k m ≤ extremalMaxRecoveryTime F n k m :=
  le_extremalMaxRecoveryTime F hk m fun G hG ↦
    (extremalAvgRecoveryTime_le G hG m).trans
      (avgExpectedRecoveryTime_le_maxExpectedRecoveryTime G m)

private lemma exists_min_rank_eq (F : Type*) [Field F] [Finite F]
    {n k : ℕ} (hk : k ≤ n) (f : Matrix (Fin k) (Fin n) F → ℝ) :
    ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k ∧
      ∀ G' : Matrix (Fin k) (Fin n) F, G'.rank = k → f G ≤ f G' := by
  classical
  have hfin : Fintype F := Fintype.ofFinite F
  obtain ⟨G₀, hG₀⟩ := exists_rank_eq_of_le F hk
  obtain ⟨G, hGP, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ G.rank = k) f
    ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ G₀, hG₀⟩⟩
  exact ⟨G, (Finset.mem_filter.mp hGP).2, fun G' hG' ↦
    hmin G' (Finset.mem_filter.mpr ⟨Finset.mem_univ G', hG'⟩)⟩

/-- Over a finite field, `extremalMaxRecoveryTime` is attained by some rank-`k` matrix. -/
theorem exists_eq_extremalMaxRecoveryTime (F : Type*) [Field F] [Finite F]
    {n k : ℕ} (hk : k ≤ n) (m : ℕ) : ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k ∧
      maxExpectedRecoveryTime G m = extremalMaxRecoveryTime F n k m := by
  obtain ⟨G, hG, hmin⟩ := exists_min_rank_eq F hk (fun G ↦ maxExpectedRecoveryTime G m)
  exact ⟨G, hG, le_antisymm (le_extremalMaxRecoveryTime F hk m hmin)
    (extremalMaxRecoveryTime_le G hG m)⟩

/-- Over a finite field, `extremalAvgRecoveryTime` is attained by some rank-`k` matrix. -/
theorem exists_eq_extremalAvgRecoveryTime (F : Type*) [Field F] [Finite F]
    {n k : ℕ} (hk : k ≤ n) (m : ℕ) : ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k ∧
      avgExpectedRecoveryTime G m = extremalAvgRecoveryTime F n k m := by
  obtain ⟨G, hG, hmin⟩ := exists_min_rank_eq F hk (fun G ↦ avgExpectedRecoveryTime G m)
  exact ⟨G, hG, le_antisymm (le_extremalAvgRecoveryTime F hk m hmin)
    (extremalAvgRecoveryTime_le G hG m)⟩

end ExtremalParameters

section AlphaCountAndSystematic
variable {F : Type*} [Field F] {k n : ℕ}

/-- The counting function `α_I(s)`: the number of `I`-recovering `s`-subsets of `[n]`. -/
noncomputable def alphaCount (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (s : ℕ) : ℕ :=
  let _ := Classical.decPred fun S : Finset (Fin n) ↦ IsRecoveringSet G I S
  (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S ↦ IsRecoveringSet G I S).card

/-- Definitional unfolding of `alphaCount`. -/
theorem alphaCount_def (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦ IsRecoveringSet G I S] : alphaCount G I s =
      (((Finset.univ : Finset (Fin n)).powersetCard s).filter
        fun S ↦ IsRecoveringSet G I S).card := by
  dsimp [alphaCount]; rw [@Finset.filter_congr_decidable _ _ _ (Classical.decPred _) _]

/-- For nonempty `I`, `α_I(0) = 0`. -/
@[simp] theorem alphaCount_zero_of_nonempty (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} (hI : I.Nonempty) : alphaCount G I 0 = 0 := by
  classical
  rw [alphaCount_def, Finset.powersetCard_zero, Finset.filter_singleton,
    ite_eq_right_iff.mpr (fun h ↦ (not_isRecoveringSet_empty_right G hI h).elim), Finset.card_empty]

/-- If `I ⊆ J`, then `α_J(s) ≤ α_I(s)`. -/
theorem alphaCount_anti_left (G : Matrix (Fin k) (Fin n) F)
    {I J : Finset (Fin k)} (hIJ : I ⊆ J) (s : ℕ) : alphaCount G J s ≤ alphaCount G I s := by
  classical
  rw [alphaCount_def, alphaCount_def]
  exact Finset.card_le_card fun S hS ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.anti_left hIJ⟩

/-- Scaling each column of `G` by a nonzero scalar preserves `I`-recovering sets. -/
theorem isRecoveringSet_col_smul (G : Matrix (Fin k) (Fin n) F)
    (c : Fin n → F) (hc : ∀ j, c j ≠ 0) (I : Finset (Fin k)) (S : Finset (Fin n)) :
    IsRecoveringSet (Matrix.of fun i j ↦ c j * G i j) I S ↔ IsRecoveringSet G I S := by
  have hspan : Submodule.span F ((Matrix.of fun i j ↦ c j * G i j).col '' (S : Set (Fin n))) =
      Submodule.span F (G.col '' (S : Set (Fin n))) := by
    rw [Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
      iSup_image, iSup_image]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    have hcol : (Matrix.of fun i j' ↦ c j' * G i j').col j = c j • G.col j := rfl
    rw [hcol]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (c j) (hc j)) (G.col j)
  simp_rw [isRecoveringSet_iff, hspan]

/-- Scaling each column of `G` by a nonzero scalar preserves `α_I(s)`. -/
theorem alphaCount_col_smul (G : Matrix (Fin k) (Fin n) F)
    (c : Fin n → F) (hc : ∀ j, c j ≠ 0) (I : Finset (Fin k)) (s : ℕ) :
    alphaCount (Matrix.of fun i j ↦ c j * G i j) I s = alphaCount G I s := by
  classical
  have hpred : (fun S : Finset (Fin n) ↦ IsRecoveringSet (Matrix.of fun i j ↦ c j * G i j) I S) =
      fun S ↦ IsRecoveringSet G I S := funext fun S ↦ propext (isRecoveringSet_col_smul G c hc I S)
  rw [alphaCount_def, alphaCount_def]; simp_rw [hpred]

/-- Reindexing the columns of `G` by a bijection preserves `α_I(s)`. -/
theorem alphaCount_reindex_cols {n' : ℕ} (G : Matrix (Fin k) (Fin n) F)
    (e : Fin n' ≃ Fin n) (I : Finset (Fin k)) (s : ℕ) :
    alphaCount (G.submatrix id e) I s = alphaCount G I s := by
  classical
  rw [alphaCount_def, alphaCount_def]
  have himg : ∀ S : Finset (Fin n'),
      IsRecoveringSet (G.submatrix id e) I S ↔ IsRecoveringSet G I (S.image e) := by
    intro S
    have hset : (G.submatrix id e).col '' (S : Set (Fin n')) =
        G.col '' ((S.image e : Finset (Fin n)) : Set (Fin n)) := by
      ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    simp_rw [isRecoveringSet_iff, hset]
  refine Finset.card_bij (fun S _ ↦ S.image e) ?_ ?_ ?_
  · intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    exact ⟨⟨Finset.subset_univ _, (Finset.card_image_of_injective S e.injective).trans hS.1.2⟩,
      (himg S).mp hS.2⟩
  · intro S₁ _ S₂ _ h; exact Finset.image_injective e.injective h
  · intro T hT; rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.image e.symm, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injective T e.symm.injective).trans hT.1.2⟩,
      ?_⟩, ?_⟩
    · rw [himg, Finset.image_image]; simpa using hT.2
    · rw [Finset.image_image]; simp

/-- The number of non-recovering `s`-subsets of `[n]` equals `n.choose s - α_I(s)`. -/
theorem card_not_isRecoveringSet_eq_choose_sub_alphaCount
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦ IsRecoveringSet G I S] :
    (((Finset.univ : Finset (Fin n)).powersetCard s).filter
      fun S ↦ ¬ IsRecoveringSet G I S).card = n.choose s - alphaCount G I s := by
  rw [alphaCount_def]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).powersetCard s) (fun S ↦ IsRecoveringSet G I S)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsum
  exact Nat.eq_sub_of_add_eq' hsum

/-- `G` is systematic if `k ≤ n` and its first `k` columns form the `k × k` identity matrix. -/
def IsSystematic (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∃ hk : k ≤ n, G.submatrix id (Fin.castLE hk) = 1

/-- Definitional unfolding of `IsSystematic`. -/
theorem isSystematic_def (G : Matrix (Fin k) (Fin n) F) :
    IsSystematic G ↔ ∃ hk : k ≤ n, G.submatrix id (Fin.castLE hk) = 1 := Iff.rfl

/-- A systematic `k × n` matrix satisfies `k ≤ n`. -/
theorem IsSystematic.le {G : Matrix (Fin k) (Fin n) F} (h : IsSystematic G) : k ≤ n := h.1

/-- In a systematic matrix `G`, column `Fin.castLE h.le i` equals `Pi.single i 1`. -/
theorem IsSystematic.col_castLE {G : Matrix (Fin k) (Fin n) F}
    (h : IsSystematic G) (i : Fin k) : G.col (Fin.castLE h.le i) = Pi.single i (1 : F) := by
  ext r
  have hij : (G.submatrix id (Fin.castLE h.le)) r i = (1 : Matrix (Fin k) (Fin k) F) r i :=
    congrFun (congrFun h.2 r) i
  simpa [Matrix.col_apply, Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    using hij

/-- Every systematic `k × n` matrix has rank `k`. -/
theorem IsSystematic.rank_eq {G : Matrix (Fin k) (Fin n) F} (h : IsSystematic G) : G.rank = k := by
  refine le_antisymm (Matrix.rank_le_height G) ?_
  calc k = (1 : Matrix (Fin k) (Fin k) F).rank := by simp
    _ = (G.submatrix id (Fin.castLE h.le)).rank := by rw [h.2]
    _ ≤ G.rank := Matrix.rank_submatrix_le G id (Fin.castLE h.le)

/-- For systematic `G`, any `S` containing `I.image (Fin.castLE h.le)` is `I`-recovering. -/
theorem IsSystematic.isRecoveringSet_of_subset {G : Matrix (Fin k) (Fin n) F}
    (h : IsSystematic G) {I : Finset (Fin k)} {S : Finset (Fin n)}
    (hsub : I.image (Fin.castLE h.le) ⊆ S) : IsRecoveringSet G I S := by
  intro i hi; rw [← h.col_castLE i]
  exact Submodule.subset_span ⟨Fin.castLE h.le i, hsub (Finset.mem_image_of_mem _ hi), rfl⟩

end AlphaCountAndSystematic

/-! ### Section 2.1: Projective Geometric Formulation -/

section GeometricFormulation
variable {F : Type*} [Field F] {k n : ℕ}

/-- Every standard basis vector `Pi.single i (1 : F)` in `Fin k → F` is nonzero. -/
theorem single_one_ne_zero (i : Fin k) : (Pi.single i (1 : F) : Fin k → F) ≠ 0 := by
  intro h; have hi : (Pi.single i (1 : F) : Fin k → F) i = 0 := by rw [h, Pi.zero_apply]
  simp at hi

/-- The `i`-th fundamental point `E_i = ⟨e_i⟩` in `ℙ F (Fin k → F)`. -/
def fundamentalPoint (i : Fin k) : Projectivization F (Fin k → F) :=
  Projectivization.mk F (Pi.single i (1 : F)) (single_one_ne_zero i)

/-- Definitional unfolding of `fundamentalPoint`. -/
theorem fundamentalPoint_def (i : Fin k) : fundamentalPoint (F := F) i =
    Projectivization.mk F (Pi.single i (1 : F)) (single_one_ne_zero i) := rfl

/-- The underlying `F`-submodule of `fundamentalPoint i` is `F ∙ Pi.single i 1`. -/
@[simp] theorem submodule_fundamentalPoint (i : Fin k) :
    (fundamentalPoint (F := F) i).submodule = F ∙ Pi.single i (1 : F) := rfl

/-- `i ↦ fundamentalPoint i` is injective. -/
theorem fundamentalPoint_injective :
    Function.Injective (fundamentalPoint (F := F) (k := k)) := by
  intro i j hij
  have hmem : Pi.single i (1 : F) ∈ (fundamentalPoint (F := F) j).submodule := by
    rw [← hij, submodule_fundamentalPoint]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hi : (c • Pi.single j (1 : F) : Fin k → F) i = (Pi.single i (1 : F) : Fin k → F) i := by
    rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero] at hi
  split_ifs at hi with hji
  · exact hji
  · exact absurd hi.symm one_ne_zero

/-- The set `ℱ_I = {E_i : i ∈ I}` of fundamental points indexed by `I`. -/
def fundamentalPointSet (I : Finset (Fin k)) : Set (Projectivization F (Fin k → F)) :=
  fundamentalPoint '' (I : Set (Fin k))

/-- Definitional unfolding of `fundamentalPointSet`. -/
theorem fundamentalPointSet_def (I : Finset (Fin k)) :
    fundamentalPointSet (F := F) I = fundamentalPoint '' (I : Set (Fin k)) := rfl

/-- Membership in `fundamentalPointSet I`. -/
@[simp, grind =] theorem mem_fundamentalPointSet (I : Finset (Fin k))
    (p : Projectivization F (Fin k → F)) :
    p ∈ fundamentalPointSet (F := F) I ↔ ∃ i ∈ I, fundamentalPoint i = p := Iff.rfl

/-- `fundamentalPointSet` is monotone in `I`. -/
theorem fundamentalPointSet_mono {I J : Finset (Fin k)} (hIJ : I ⊆ J) :
    fundamentalPointSet (F := F) I ⊆ fundamentalPointSet J :=
  Set.image_mono (Finset.coe_subset.mpr hIJ)

/-- `fundamentalPointSet ∅ = ∅`. -/
@[simp] theorem fundamentalPointSet_empty :
    fundamentalPointSet (F := F) (∅ : Finset (Fin k)) = ∅ := by simp [fundamentalPointSet_def]

/-- The projective system associated to a matrix `G` with nonzero columns. -/
def projSystemOfCols (G : Matrix (Fin k) (Fin n) F) (hcol : ∀ j, G.col j ≠ 0) :
    Fin n → Projectivization F (Fin k → F) := fun j ↦ Projectivization.mk F (G.col j) (hcol j)

/-- Definitional unfolding of `projSystemOfCols`. -/
theorem projSystemOfCols_def (G : Matrix (Fin k) (Fin n) F) (hcol : ∀ j, G.col j ≠ 0) :
    projSystemOfCols G hcol = fun j ↦ Projectivization.mk F (G.col j) (hcol j) := rfl

/-- Pointwise evaluation of `projSystemOfCols`. -/
@[simp] theorem projSystemOfCols_apply (G : Matrix (Fin k) (Fin n) F)
    (hcol : ∀ j, G.col j ≠ 0) (j : Fin n) :
    projSystemOfCols G hcol j = Projectivization.mk F (G.col j) (hcol j) := rfl

/-- A generator matrix constructed from a projective system `P` using representatives. -/
noncomputable def generatorMatrixOfProjSystem
    (P : Fin n → Projectivization F (Fin k → F)) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j ↦ (P j).rep i

/-- Definitional unfolding of `generatorMatrixOfProjSystem`. -/
theorem generatorMatrixOfProjSystem_def (P : Fin n → Projectivization F (Fin k → F)) :
    generatorMatrixOfProjSystem P = Matrix.of fun i j ↦ (P j).rep i := rfl

/-- Entrywise evaluation of `generatorMatrixOfProjSystem`. -/
@[simp] theorem generatorMatrixOfProjSystem_apply
    (P : Fin n → Projectivization F (Fin k → F)) (i : Fin k) (j : Fin n) :
    generatorMatrixOfProjSystem P i j = (P j).rep i := rfl

/-- The `j`-th column of `generatorMatrixOfProjSystem P` is `(P j).rep`. -/
@[simp] theorem col_generatorMatrixOfProjSystem
    (P : Fin n → Projectivization F (Fin k → F)) (j : Fin n) :
    (generatorMatrixOfProjSystem P).col j = (P j).rep := rfl

/-- Every column of `generatorMatrixOfProjSystem P` is nonzero. -/
theorem col_generatorMatrixOfProjSystem_ne_zero
    (P : Fin n → Projectivization F (Fin k → F)) (j : Fin n) :
    (generatorMatrixOfProjSystem P).col j ≠ 0 := Projectivization.rep_ne_zero (P j)

/-- `projSystemOfCols (generatorMatrixOfProjSystem P) _ = P`. -/
theorem projSystemOfCols_generatorMatrixOfProjSystem
    (P : Fin n → Projectivization F (Fin k → F)) :
    projSystemOfCols (generatorMatrixOfProjSystem P)
      (col_generatorMatrixOfProjSystem_ne_zero P) = P := by
  ext1 j; exact Projectivization.mk_rep (P j)

/-- `(generatorMatrixOfProjSystem P).rank` equals the finrank of `(span (range P)).submodule`. -/
theorem rank_generatorMatrixOfProjSystem (P : Fin n → Projectivization F (Fin k → F)) :
    (generatorMatrixOfProjSystem P).rank =
      Module.finrank F (Projectivization.Subspace.span (Set.range P)).submodule := by
  rw [Matrix.rank_eq_finrank_span_cols, Projectivization.Subspace.submodule_span_eq_span_rep,
    ← Set.range_comp]; rfl

/-- If `span (range P) = ⊤`, then `(generatorMatrixOfProjSystem P).rank = k`. -/
theorem rank_generatorMatrixOfProjSystem_of_span_eq_top
    (P : Fin n → Projectivization F (Fin k → F))
    (hP : Projectivization.Subspace.span (Set.range P) = ⊤) :
    (generatorMatrixOfProjSystem P).rank = k := by
  rw [rank_generatorMatrixOfProjSystem, hP,
    Projectivization.Subspace.submodule.map_top, finrank_top]
  exact Module.finrank_fin_fun F

/-- `S` is `I`-recovering for `P` if `ℱ_I` is contained in the projective span of `P '' S`. -/
def IsProjRecoveringSet (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (S : Finset (Fin n)) : Prop :=
  fundamentalPointSet (F := F) I ⊆
    (Projectivization.Subspace.span (P '' (S : Set (Fin n))) :
      Set (Projectivization F (Fin k → F)))

/-- Definitional unfolding of `IsProjRecoveringSet`. -/
theorem isProjRecoveringSet_def (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (S : Finset (Fin n)) : IsProjRecoveringSet P I S ↔
      fundamentalPointSet (F := F) I ⊆
        (Projectivization.Subspace.span (P '' (S : Set (Fin n))) :
          Set (Projectivization F (Fin k → F))) := Iff.rfl

/-- Elementwise characterization of `IsProjRecoveringSet`. -/
theorem isProjRecoveringSet_iff_mem_span (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (S : Finset (Fin n)) : IsProjRecoveringSet P I S ↔
      ∀ i ∈ I, fundamentalPoint (F := F) i ∈
        Projectivization.Subspace.span (P '' (S : Set (Fin n))) := by
  rw [isProjRecoveringSet_def, fundamentalPointSet_def, Set.image_subset_iff]; rfl

/-- Enlarging `S` preserves `IsProjRecoveringSet`. -/
theorem IsProjRecoveringSet.mono {P : Fin n → Projectivization F (Fin k → F)}
    {I : Finset (Fin k)} {S T : Finset (Fin n)}
    (hS : IsProjRecoveringSet P I S) (hST : S ⊆ T) : IsProjRecoveringSet P I T :=
  hS.trans (Projectivization.Subspace.monotone_span (Set.image_mono (Finset.coe_subset.mpr hST)))

/-- Shrinking `I` preserves `IsProjRecoveringSet`. -/
theorem IsProjRecoveringSet.anti_left {P : Fin n → Projectivization F (Fin k → F)}
    {I J : Finset (Fin k)} {S : Finset (Fin n)}
    (hJ : IsProjRecoveringSet P J S) (hIJ : I ⊆ J) : IsProjRecoveringSet P I S :=
  (fundamentalPointSet_mono hIJ).trans hJ

/-- The projective recovering-set counting function `α_I(𝒫, s)`. -/
noncomputable def projAlphaCount (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (s : ℕ) : ℕ :=
  let _ := Classical.decPred fun S : Finset (Fin n) ↦ IsProjRecoveringSet P I S
  (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S ↦ IsProjRecoveringSet P I S).card

/-- Definitional unfolding of `projAlphaCount`. -/
theorem projAlphaCount_def (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦ IsProjRecoveringSet P I S] : projAlphaCount P I s =
      (((Finset.univ : Finset (Fin n)).powersetCard s).filter
        fun S ↦ IsProjRecoveringSet P I S).card := by
  dsimp [projAlphaCount]; rw [@Finset.filter_congr_decidable _ _ _ (Classical.decPred _) _]

/-- The projective generalized random access variable `τ_I(𝒫)` valued in `ℕ∞`. -/
noncomputable def projRecoveryTimeENat (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (ω : ℕ → Fin n) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : IsProjRecoveringSet P I (observedSet ω r)), (r : ℕ∞)

/-- Definitional unfolding of `projRecoveryTimeENat`. -/
theorem projRecoveryTimeENat_def (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (ω : ℕ → Fin n) : projRecoveryTimeENat P I ω =
      ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : IsProjRecoveringSet P I (observedSet ω r)), (r : ℕ∞) := rfl

/-- The expected projective recovery time `𝔼[τ_I(𝒫)]`. -/
noncomputable def expectedProjRecoveryTime (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) : ℝ :=
  (∫⁻ ω, (projRecoveryTimeENat P I ω).toENNReal ∂(samplingMeasure n)).toReal

/-- Definitional unfolding of `expectedProjRecoveryTime`. -/
theorem expectedProjRecoveryTime_def (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) : expectedProjRecoveryTime P I =
      (∫⁻ ω, (projRecoveryTimeENat P I ω).toENNReal ∂(samplingMeasure n)).toReal := rfl

/-- Worst-case expected projective recovery time `T_max^{(m)}(𝒫)`. -/
noncomputable def maxExpectedProjRecoveryTime (P : Fin n → Projectivization F (Fin k → F))
    (m : ℕ) : ℝ :=
  sSup ((fun I ↦ expectedProjRecoveryTime P I) ''
    (Finset.powersetCard m (Finset.univ : Finset (Fin k)) : Set (Finset (Fin k))))

/-- Definitional unfolding of `maxExpectedProjRecoveryTime`. -/
theorem maxExpectedProjRecoveryTime_def (P : Fin n → Projectivization F (Fin k → F)) (m : ℕ) :
    maxExpectedProjRecoveryTime P m = sSup ((fun I ↦ expectedProjRecoveryTime P I) ''
      (Finset.powersetCard m (Finset.univ : Finset (Fin k)) : Set (Finset (Fin k)))) := rfl

/-- Average expected projective recovery time `T_avg^{(m)}(𝒫)`. -/
noncomputable def avgExpectedProjRecoveryTime (P : Fin n → Projectivization F (Fin k → F))
    (m : ℕ) : ℝ :=
  (∑ I ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)),
    expectedProjRecoveryTime P I) / (k.choose m : ℝ)

/-- Definitional unfolding of `avgExpectedProjRecoveryTime`. -/
theorem avgExpectedProjRecoveryTime_def (P : Fin n → Projectivization F (Fin k → F)) (m : ℕ) :
    avgExpectedProjRecoveryTime P m =
      (∑ I ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)),
        expectedProjRecoveryTime P I) / (k.choose m : ℝ) := rfl

/-- Scaling each column of `G` by a nonzero scalar preserves expected recovery time. -/
theorem expectedRecoveryTime_col_smul (G : Matrix (Fin k) (Fin n) F)
    (c : Fin n → F) (hc : ∀ j, c j ≠ 0) (I : Finset (Fin k)) :
    expectedRecoveryTime (Matrix.of fun i j ↦ c j * G i j) I = expectedRecoveryTime G I := by
  have htau : ∀ ω, recoveryTimeENat (Matrix.of fun i j ↦ c j * G i j) I ω =
      recoveryTimeENat G I ω := fun ω ↦ by
    simp only [recoveryTimeENat_def, isRecoveringSet_col_smul G c hc]
  simp_rw [expectedRecoveryTime_def, htau]

/-- Projective recovery for `projSystemOfCols G hcol` coincides with linear recovery for `G`. -/
theorem isProjRecoveringSet_projSystemOfCols (G : Matrix (Fin k) (Fin n) F)
    (hcol : ∀ j, G.col j ≠ 0) (I : Finset (Fin k)) (S : Finset (Fin n)) :
    IsProjRecoveringSet (projSystemOfCols G hcol) I S ↔ IsRecoveringSet G I S := by
  have hsub : (Projectivization.Subspace.span
      ((projSystemOfCols G hcol) '' (S : Set (Fin n)))).submodule =
      Submodule.span F (G.col '' (S : Set (Fin n))) := by
    rw [Projectivization.Subspace.submodule_span, Submodule.span_eq_iSup_of_singleton_spans,
      iSup_image, iSup_image]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    rw [projSystemOfCols_apply, Projectivization.submodule_mk]
  rw [isProjRecoveringSet_iff_mem_span, isRecoveringSet_iff]
  refine forall₂_congr fun i _ ↦ ?_
  rw [fundamentalPoint_def, ← Projectivization.Subspace.mem_submodule_iff, hsub]

/-- Projective recovery for `P` coincides with linear recovery for
`generatorMatrixOfProjSystem P`. -/
theorem isProjRecoveringSet_iff (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (S : Finset (Fin n)) :
    IsProjRecoveringSet P I S ↔ IsRecoveringSet (generatorMatrixOfProjSystem P) I S := by
  have h := isProjRecoveringSet_projSystemOfCols (generatorMatrixOfProjSystem P)
    (col_generatorMatrixOfProjSystem_ne_zero P) I S
  rwa [projSystemOfCols_generatorMatrixOfProjSystem] at h

/-- `projAlphaCount P I s = alphaCount (generatorMatrixOfProjSystem P) I s`. -/
theorem projAlphaCount_eq_alphaCount (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (s : ℕ) :
    projAlphaCount P I s = alphaCount (generatorMatrixOfProjSystem P) I s := by
  classical
  have hpred : (fun S : Finset (Fin n) ↦ IsProjRecoveringSet P I S) =
      fun S ↦ IsRecoveringSet (generatorMatrixOfProjSystem P) I S :=
    funext fun S ↦ propext (isProjRecoveringSet_iff P I S)
  rw [projAlphaCount_def, alphaCount_def]; simp_rw [hpred]

/-- `projRecoveryTimeENat P I ω = recoveryTimeENat (generatorMatrixOfProjSystem P) I ω`. -/
theorem projRecoveryTimeENat_eq (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) (ω : ℕ → Fin n) :
    projRecoveryTimeENat P I ω = recoveryTimeENat (generatorMatrixOfProjSystem P) I ω := by
  simp only [projRecoveryTimeENat_def, recoveryTimeENat_def, isProjRecoveringSet_iff]

/-- `expectedProjRecoveryTime P I = expectedRecoveryTime (generatorMatrixOfProjSystem P) I`. -/
theorem expectedProjRecoveryTime_eq (P : Fin n → Projectivization F (Fin k → F))
    (I : Finset (Fin k)) :
    expectedProjRecoveryTime P I = expectedRecoveryTime (generatorMatrixOfProjSystem P) I := by
  simp_rw [expectedProjRecoveryTime_def, expectedRecoveryTime_def, projRecoveryTimeENat_eq]

/-- `maxExpectedProjRecoveryTime P m =
maxExpectedRecoveryTime (generatorMatrixOfProjSystem P) m`. -/
theorem maxExpectedProjRecoveryTime_eq (P : Fin n → Projectivization F (Fin k → F)) (m : ℕ) :
    maxExpectedProjRecoveryTime P m =
      maxExpectedRecoveryTime (generatorMatrixOfProjSystem P) m := by
  simp_rw [maxExpectedProjRecoveryTime_def, maxExpectedRecoveryTime_def,
    expectedProjRecoveryTime_eq]

/-- `avgExpectedProjRecoveryTime P m =
avgExpectedRecoveryTime (generatorMatrixOfProjSystem P) m`. -/
theorem avgExpectedProjRecoveryTime_eq (P : Fin n → Projectivization F (Fin k → F)) (m : ℕ) :
    avgExpectedProjRecoveryTime P m =
      avgExpectedRecoveryTime (generatorMatrixOfProjSystem P) m := by
  simp_rw [avgExpectedProjRecoveryTime_def, avgExpectedRecoveryTime_def,
    expectedProjRecoveryTime_eq]

/-- `projAlphaCount (projSystemOfCols G hcol) I s = alphaCount G I s`. -/
theorem projAlphaCount_projSystemOfCols (G : Matrix (Fin k) (Fin n) F)
    (hcol : ∀ j, G.col j ≠ 0) (I : Finset (Fin k)) (s : ℕ) :
    projAlphaCount (projSystemOfCols G hcol) I s = alphaCount G I s := by
  classical
  have hpred : (fun S : Finset (Fin n) ↦ IsProjRecoveringSet (projSystemOfCols G hcol) I S) =
      fun S ↦ IsRecoveringSet G I S :=
    funext fun S ↦ propext (isProjRecoveringSet_projSystemOfCols G hcol I S)
  rw [projAlphaCount_def, alphaCount_def]; simp_rw [hpred]

/-- `projRecoveryTimeENat (projSystemOfCols G hcol) I ω = recoveryTimeENat G I ω`. -/
theorem projRecoveryTimeENat_projSystemOfCols (G : Matrix (Fin k) (Fin n) F)
    (hcol : ∀ j, G.col j ≠ 0) (I : Finset (Fin k)) (ω : ℕ → Fin n) :
    projRecoveryTimeENat (projSystemOfCols G hcol) I ω = recoveryTimeENat G I ω := by
  simp only [projRecoveryTimeENat_def, recoveryTimeENat_def, isProjRecoveringSet_projSystemOfCols]

/-- `expectedProjRecoveryTime (projSystemOfCols G hcol) I = expectedRecoveryTime G I`. -/
theorem expectedProjRecoveryTime_projSystemOfCols (G : Matrix (Fin k) (Fin n) F)
    (hcol : ∀ j, G.col j ≠ 0) (I : Finset (Fin k)) :
    expectedProjRecoveryTime (projSystemOfCols G hcol) I = expectedRecoveryTime G I := by
  simp_rw [expectedProjRecoveryTime_def, expectedRecoveryTime_def,
    projRecoveryTimeENat_projSystemOfCols]

/-- `maxExpectedProjRecoveryTime (projSystemOfCols G hcol) m = maxExpectedRecoveryTime G m`. -/
theorem maxExpectedProjRecoveryTime_projSystemOfCols (G : Matrix (Fin k) (Fin n) F)
    (hcol : ∀ j, G.col j ≠ 0) (m : ℕ) :
    maxExpectedProjRecoveryTime (projSystemOfCols G hcol) m = maxExpectedRecoveryTime G m := by
  simp_rw [maxExpectedProjRecoveryTime_def, maxExpectedRecoveryTime_def,
    expectedProjRecoveryTime_projSystemOfCols]

/-- `avgExpectedProjRecoveryTime (projSystemOfCols G hcol) m = avgExpectedRecoveryTime G m`. -/
theorem avgExpectedProjRecoveryTime_projSystemOfCols (G : Matrix (Fin k) (Fin n) F)
    (hcol : ∀ j, G.col j ≠ 0) (m : ℕ) :
    avgExpectedProjRecoveryTime (projSystemOfCols G hcol) m = avgExpectedRecoveryTime G m := by
  simp_rw [avgExpectedProjRecoveryTime_def, avgExpectedRecoveryTime_def,
    expectedProjRecoveryTime_projSystemOfCols]

end GeometricFormulation


end Papers.arxiv_2608_20152
