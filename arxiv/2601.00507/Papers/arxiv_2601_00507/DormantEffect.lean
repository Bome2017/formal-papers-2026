module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Fanny Yang, Thomas Icard,
   "Counterfactual Spaces", arXiv:2601.00507 (v1), https://arxiv.org/abs/2601.00507. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00507.Basic

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Dormant vs. Active Causal Effects and Marginalisation Non-Invariance

This module formalizes Section 2.2 (, ,
, and lines 143–144 marginalisation analysis) of Junhyung Park, Fanny Yang,
and Thomas Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, on canonical
`ProbabilityTheory.CausalSpace` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00507.hasActiveCausalEffect_marginalize_iff`,
  `Papers.arxiv_2601_00507.hasActiveCausalEffect_of_measurableSet_cylinderEvents`: invariance of
  active causal effects under coordinate marginalisation onto any subset `R : Set T`.
- `Papers.arxiv_2601_00507.dormantCausalSpace`,
  `Papers.arxiv_2601_00507.dormantCausalSpace_obs_targetZero`,
  `Papers.arxiv_2601_00507.dormantCausalSpace_kernel_zero_eq_obs_on_coord3`,
  `Papers.arxiv_2601_00507.dormantCausalSpace_kernel_one_targetZero`,
  `Papers.arxiv_2601_00507.dormantCausalSpace_kernel_zero_one_targetZero`: concrete binary
  three-component causal space on $\{0, 1\}^3$ realizing the interventional probability table.
- `Papers.arxiv_2601_00507.dormantCausalSpace_hasActiveCausalEffectSigma`,
  `Papers.arxiv_2601_00507.dormantCausalSpace_hasDormantCausalEffectSigma`,
  `Papers.arxiv_2601_00507.dormantCausalSpace_marginalize_hasNoCausalEffectSigma`: verification
  that $\mathscr{H}_2$ has an active causal effect on $\mathscr{H}_3$, $\mathscr{H}_1$ has a
  dormant causal effect on $\mathscr{H}_3$, and marginalising out $\Omega_2$ turns that dormant
  causal effect into no causal effect.

## Source correspondence

Corresponds to `Sections/Preliminaries.tex`:
- , , ,
  : reused from `PaperLib.Statistics.Causal.CausalSpace`
  (`ProbabilityTheory.CausalSpace` and its causal-effect / intervention / marginalisation API).
- , , and lines 143–144 marginalisation analysis:
  `hasActiveCausalEffect_marginalize_iff`, `hasActiveCausalEffect_of_measurableSet_cylinderEvents`,
  `dormantCausalSpace`, `dormantCausalSpace_hasActiveCausalEffectSigma`,
  `dormantCausalSpace_hasDormantCausalEffectSigma`,
  `dormantCausalSpace_marginalize_hasNoCausalEffectSigma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section DormantCausalEffectExample

/-- Active causal effect is invariant under coordinate marginalisation onto any subset `R : Set T`
containing the intervened coordinates and the target event's coordinates. -/
theorem hasActiveCausalEffect_marginalize_iff {T : Type*} {E : T → Type*}
    [∀ t, MeasurableSpace (E t)] (C : CausalSpace E) (R : Set T) (U : Set R)
    {A : Set (∀ r : R, E r.1)} (hA : MeasurableSet A) :
    (C.marginalize R).HasActiveCausalEffect U A ↔
      C.HasActiveCausalEffect (Subtype.val '' U) (R.domRestrict ⁻¹' A) := by
  have hrm : Measurable (R.domRestrict : (∀ t, E t) → ∀ r : R, E r.1) :=
    (measurable_restrict_cylinderEvents R).mono cylinderEvents_le_pi le_rfl
  obtain ⟨ω₀⟩ := C.nonempty_space
  rw [CausalSpace.hasActiveCausalEffect_iff, CausalSpace.hasActiveCausalEffect_iff,
    CausalSpace.marginalize_obs, Measure.map_apply hrm hA]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨ω, hω⟩ ↦ ⟨R.domRestrict ω, ?_⟩⟩
  · classical
    let ω : ∀ t, E t := fun t ↦ if ht : t ∈ R then x ⟨t, ht⟩ else ω₀ t
    have hagree : ∀ r ∈ U, ω r.1 = x r := fun r _ ↦ dite_eq_left r.2
    rw [C.marginalize_kernel_apply R U x ω hagree, Measure.map_apply hrm hA] at hx
    exact ⟨ω, hx⟩
  · rw [C.marginalize_kernel_apply R U (R.domRestrict ω) ω (fun _ _ ↦ rfl),
      Measure.map_apply hrm hA]
    exact hω

/-- Active causal effect of `U₀ ⊆ R` on any `cylinderEvents R`-measurable event `B` is invariant
under marginalising `C` onto `R`. -/
theorem hasActiveCausalEffect_of_measurableSet_cylinderEvents {T : Type*} {E : T → Type*}
    [∀ t, MeasurableSpace (E t)] (C : CausalSpace E) {R U₀ : Set T} (hU : U₀ ⊆ R)
    {B : Set (∀ t, E t)} (hB : MeasurableSet[cylinderEvents R] B) :
    C.HasActiveCausalEffect U₀ B ↔
      ∃ A : Set (∀ r : R, E r.1), MeasurableSet A ∧ R.domRestrict ⁻¹' A = B ∧
        (C.marginalize R).HasActiveCausalEffect (Subtype.val ⁻¹' U₀) A := by
  have himg : (Subtype.val '' (Subtype.val ⁻¹' U₀ : Set R) : Set T) = U₀ := by
    ext t
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, htU⟩ ↦ htU, fun htU ↦ ⟨hU htU, htU⟩⟩
  refine ⟨fun hC ↦ ?_, ?_⟩
  · rw [cylinderEvents_eq_comap_domRestrict R] at hB
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    refine ⟨A, hA, rfl, ?_⟩
    rw [hasActiveCausalEffect_marginalize_iff C R (Subtype.val ⁻¹' U₀) hA, himg]
    exact hC
  · rintro ⟨A, hA, rfl, hM⟩
    have hC := (hasActiveCausalEffect_marginalize_iff C R (Subtype.val ⁻¹' U₀) hA).mp hM
    rwa [himg] at hC

/-- Helper constructor for a binary triple outcome `(b₁, b₂, b₃) : Fin 3 → Bool`. -/
def tripleOutcome (b₁ b₂ b₃ : Bool) : Fin 3 → Bool :=
  ![b₁, b₂, b₃]

@[simp]
theorem tripleOutcome_zero (b₁ b₂ b₃ : Bool) : tripleOutcome b₁ b₂ b₃ 0 = b₁ := rfl

@[simp]
theorem tripleOutcome_one (b₁ b₂ b₃ : Bool) : tripleOutcome b₁ b₂ b₃ 1 = b₂ := rfl

@[simp]
theorem tripleOutcome_two (b₁ b₂ b₃ : Bool) : tripleOutcome b₁ b₂ b₃ 2 = b₃ := rfl

/-- Uniform observational probability measure $\mathbb{P}$ on $\{0, 1\}^3$ assigning mass $1/8$ to
each of the $8$ outcomes. -/
noncomputable def dormantObs : Measure (Fin 3 → Bool) :=
  ∑ ω : Fin 3 → Bool, ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ω

private theorem sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    (∑ ω : Fin 3 → Bool, f ω) =
      f (tripleOutcome false false false) + f (tripleOutcome true false false) +
      f (tripleOutcome false true false) + f (tripleOutcome false false true) +
      f (tripleOutcome true true false) + f (tripleOutcome true false true) +
      f (tripleOutcome false true true) + f (tripleOutcome true true true) := by
  have heq : (Finset.univ : Finset (Fin 3 → Bool)) =
      {tripleOutcome false false false, tripleOutcome true false false,
       tripleOutcome false true false, tripleOutcome false false true,
       tripleOutcome true true false, tripleOutcome true false true,
       tripleOutcome false true true, tripleOutcome true true true} := by
    ext ω
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases h0 : ω 0 <;> rcases h1 : ω 1 <;> rcases h2 : ω 2
    all_goals
      have hω : ω = tripleOutcome (ω 0) (ω 1) (ω 2) := by
        ext i; fin_cases i <;> rfl
      rw [hω, h0, h1, h2]
      decide
  rw [heq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

/-- `dormantObs` is a probability measure on `Fin 3 → Bool`. -/
instance instIsProbabilityMeasureDormantObs : IsProbabilityMeasure dormantObs := by
  refine ⟨?_⟩
  rw [dormantObs, sum_fin3_bool]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  norm_cast
  norm_num

/-- Evaluation of `dormantObs` on any singleton `{ω}` equals `1 / 8`. -/
@[simp]
theorem dormantObs_singleton (ω : Fin 3 → Bool) :
    dormantObs {ω} = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  rw [dormantObs, sum_fin3_bool]
  have hω : ω = tripleOutcome (ω 0) (ω 1) (ω 2) := by
    ext i; fin_cases i <;> rfl
  rw [hω]
  have hinj : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ : Bool),
      (tripleOutcome a₁ a₂ a₃ = tripleOutcome b₁ b₂ b₃) ↔
        (a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) := fun a₁ a₂ a₃ b₁ b₂ b₃ ↦
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
     fun ⟨h₁, h₂, h₃⟩ ↦ by rw [h₁, h₂, h₃]⟩
  rcases ω 0 <;> rcases ω 1 <;> rcases ω 2 <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff, hinj]

/-- Interventional distribution $K_2(0, \cdot)$ for $\omega_2 = 0$ (`ω 1 = false`). -/
noncomputable def dormantKernelTwoZero : Measure (Fin 3 → Bool) :=
  ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (tripleOutcome false false false) +
  ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (tripleOutcome true false false) +
  ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (tripleOutcome false false true) +
  ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (tripleOutcome true false true)

/-- `dormantKernelTwoZero` is a probability measure. -/
instance instIsProbabilityMeasureDormantKernelTwoZero :
    IsProbabilityMeasure dormantKernelTwoZero := by
  refine ⟨?_⟩
  simp only [dormantKernelTwoZero, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  norm_cast
  norm_num

/-- Interventional distribution $K_{1,2}((0, 0), \cdot)$ for $(\omega_1, \omega_2) = (0, 0)$. -/
noncomputable def dormantKernelOneTwoZeroZero : Measure (Fin 3 → Bool) :=
  ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (tripleOutcome false false false) +
  ((7 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (tripleOutcome false false true)

/-- `dormantKernelOneTwoZeroZero` is a probability measure. -/
instance instIsProbabilityMeasureDormantKernelOneTwoZeroZero :
    IsProbabilityMeasure dormantKernelOneTwoZeroZero := by
  refine ⟨?_⟩
  simp only [dormantKernelOneTwoZeroZero, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  norm_cast
  norm_num

/-- Coordinate-`1` event `{ω | ω 1 = false}` is measurable in `cylinderEvents {1}`. -/
theorem measurableSet_coord2_false :
    MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {(1 : Fin 3)}]
      {ω : Fin 3 → Bool | ω 1 = false} := by
  change MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {(1 : Fin 3)}]
    ((fun ω : Fin 3 → Bool ↦ ω 1) ⁻¹' {false})
  exact measurable_cylinderEvent_apply (Set.mem_singleton (1 : Fin 3))
    (measurableSet_singleton false)

/-- Event `{ω | ω 0 = false ∧ ω 1 = false}` is measurable in `cylinderEvents {0, 1}`. -/
theorem measurableSet_coord12_false :
    MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {(0 : Fin 3), 1}]
      {ω : Fin 3 → Bool | ω 0 = false ∧ ω 1 = false} := by
  have h0 : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {(0 : Fin 3), 1}]
      ((fun ω : Fin 3 → Bool ↦ ω 0) ⁻¹' {false}) :=
    measurable_cylinderEvent_apply (Set.mem_insert (0 : Fin 3) {1})
      (measurableSet_singleton false)
  have h1 : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {(0 : Fin 3), 1}]
      ((fun ω : Fin 3 → Bool ↦ ω 1) ⁻¹' {false}) :=
    measurable_cylinderEvent_apply (Set.mem_insert_of_mem (0 : Fin 3) (Set.mem_singleton 1))
      (measurableSet_singleton false)
  exact h0.inter h1

/-- Causal kernels for `dormantCausalSpace` on `{0, 1}³`. -/
noncomputable def dormantKernel (S : Set (Fin 3)) :
    @Kernel (Fin 3 → Bool) (Fin 3 → Bool) (cylinderEvents S) MeasurableSpace.pi := by
  classical
  exact
    if h2 : S = {1} then
      h2 ▸ @Kernel.piecewise _ _ (cylinderEvents {1}) MeasurableSpace.pi
        {ω | ω 1 = false} _ measurableSet_coord2_false
        (@Kernel.const _ _ (cylinderEvents {1}) MeasurableSpace.pi dormantKernelTwoZero)
        ((CausalSpace.ofObs dormantObs).kernel {1})
    else if h12 : S = {0, 1} then
      h12 ▸ @Kernel.piecewise _ _ (cylinderEvents {0, 1}) MeasurableSpace.pi
        {ω | ω 0 = false ∧ ω 1 = false} _ measurableSet_coord12_false
        (@Kernel.const _ _ (cylinderEvents {0, 1}) MeasurableSpace.pi
          dormantKernelOneTwoZeroZero)
        ((CausalSpace.ofObs dormantObs).kernel {0, 1})
    else
      (CausalSpace.ofObs dormantObs).kernel S

/-- Every `dormantKernel S` is a Markov kernel. -/
instance instIsMarkovKernelDormantKernel (S : Set (Fin 3)) :
    IsMarkovKernel (dormantKernel S) := by
  classical
  dsimp [dormantKernel]
  split_ifs with h2 h12
  · subst h2; infer_instance
  · subst h12; infer_instance
  · infer_instance

/-- Concrete three-variable binary causal space illustrating dormant vs. active causal effects:
observational law `dormantObs` is uniform on `{0, 1}³`, coordinate `0` ($\mathscr{H}_1$) has a
dormant causal effect on coordinate `2` ($\mathscr{H}_3$), and coordinate `1` ($\mathscr{H}_2$)
has an active causal effect on coordinate `2` ($\mathscr{H}_3$). -/
noncomputable def dormantCausalSpace : CausalSpace (fun _ : Fin 3 ↦ Bool) where
  obs := dormantObs
  kernel := dormantKernel
  kernel_empty ω := by
    have h2 : (∅ : Set (Fin 3)) ≠ {1} := Set.empty_ne_singleton 1
    have h12 : (∅ : Set (Fin 3)) ≠ {0, 1} := by
      intro h
      have hm : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := by rw [h]; simp
      exact hm
    dsimp [dormantKernel]
    rw [dite_eq_right h2, dite_eq_right h12]
    exact (CausalSpace.ofObs dormantObs).kernel_empty ω
  kernel_inter_eq_indicator_mul S ω {A B} hA hB := by
    classical
    dsimp [dormantKernel]
    split_ifs with h2 h12
    · subst h2
      have hinA : ∀ x : Fin 3 → Bool, x ∈ A →
          (A ∩ B).indicator (1 : (Fin 3 → Bool) → ℝ≥0∞) x = B.indicator 1 x := fun x hx ↦ by
        by_cases hxB : x ∈ B <;> simp [hx, hxB]
      by_cases hω1 : ω 1 = false
      · have hp : (@Kernel.piecewise _ _ (cylinderEvents {1}) MeasurableSpace.pi
            {ω | ω 1 = false} _ measurableSet_coord2_false
            (@Kernel.const _ _ (cylinderEvents {1}) MeasurableSpace.pi dormantKernelTwoZero)
            ((CausalSpace.ofObs dormantObs).kernel {1})) ω = dormantKernelTwoZero := by
          rw [Kernel.piecewise_apply]
          simp [hω1]
        rw [hp]
        have hmem_iff : ∀ ω' : Fin 3 → Bool, ω' 1 = false → (ω' ∈ A ↔ ω ∈ A) :=
          fun ω' h' ↦ mem_of_measurableSet_cylinderEvents hA fun s hs ↦ by
            rw [Set.mem_singleton_iff.mp hs, h', hω1]
        by_cases hωA : ω ∈ A
        · have h1 : tripleOutcome false false false ∈ A := (hmem_iff _ rfl).mpr hωA
          have h2' : tripleOutcome true false false ∈ A := (hmem_iff _ rfl).mpr hωA
          have h3 : tripleOutcome false false true ∈ A := (hmem_iff _ rfl).mpr hωA
          have h4 : tripleOutcome true false true ∈ A := (hmem_iff _ rfl).mpr hωA
          simp only [dormantKernelTwoZero, add_apply, smul_apply, Measure.dirac_apply,
            Set.indicator_of_mem hωA, Pi.one_apply, smul_eq_mul, one_mul,
            hinA _ h1, hinA _ h2', hinA _ h3, hinA _ h4]
        · have h1 : tripleOutcome false false false ∉ A :=
            fun hm ↦ hωA ((hmem_iff _ rfl).mp hm)
          have h2' : tripleOutcome true false false ∉ A :=
            fun hm ↦ hωA ((hmem_iff _ rfl).mp hm)
          have h3 : tripleOutcome false false true ∉ A :=
            fun hm ↦ hωA ((hmem_iff _ rfl).mp hm)
          have h4 : tripleOutcome true false true ∉ A :=
            fun hm ↦ hωA ((hmem_iff _ rfl).mp hm)
          simp [dormantKernelTwoZero, Set.indicator_of_notMem hωA, Set.mem_inter_iff,
            h1, h2', h3, h4]
      · have hp : (@Kernel.piecewise _ _ (cylinderEvents {1}) MeasurableSpace.pi
            {ω | ω 1 = false} _ measurableSet_coord2_false
            (@Kernel.const _ _ (cylinderEvents {1}) MeasurableSpace.pi dormantKernelTwoZero)
            ((CausalSpace.ofObs dormantObs).kernel {1})) ω =
            (CausalSpace.ofObs dormantObs).kernel {1} ω := by
          rw [Kernel.piecewise_apply]
          simp [hω1]
        rw [hp]
        exact (CausalSpace.ofObs dormantObs).kernel_inter_eq_indicator_mul {1} ω hA hB
    · subst h12
      have hinA : ∀ x : Fin 3 → Bool, x ∈ A →
          (A ∩ B).indicator (1 : (Fin 3 → Bool) → ℝ≥0∞) x = B.indicator 1 x := fun x hx ↦ by
        by_cases hxB : x ∈ B <;> simp [hx, hxB]
      by_cases hω01 : ω 0 = false ∧ ω 1 = false
      · have hp : (@Kernel.piecewise _ _ (cylinderEvents {0, 1}) MeasurableSpace.pi
            {ω | ω 0 = false ∧ ω 1 = false} _ measurableSet_coord12_false
            (@Kernel.const _ _ (cylinderEvents {0, 1}) MeasurableSpace.pi
              dormantKernelOneTwoZeroZero)
            ((CausalSpace.ofObs dormantObs).kernel {0, 1})) ω = dormantKernelOneTwoZeroZero := by
          rw [Kernel.piecewise_apply]
          simp [hω01.1, hω01.2]
        rw [hp]
        have hmem_iff : ∀ ω' : Fin 3 → Bool, ω' 0 = false → ω' 1 = false → (ω' ∈ A ↔ ω ∈ A) :=
          fun ω' h0' h1' ↦ mem_of_measurableSet_cylinderEvents hA fun s hs ↦ by
            rcases hs with rfl | rfl
            · exact h0'.trans hω01.1.symm
            · exact h1'.trans hω01.2.symm
        by_cases hωA : ω ∈ A
        · have h1 : tripleOutcome false false false ∈ A := (hmem_iff _ rfl rfl).mpr hωA
          have h2' : tripleOutcome false false true ∈ A := (hmem_iff _ rfl rfl).mpr hωA
          simp only [dormantKernelOneTwoZeroZero, add_apply, smul_apply, Measure.dirac_apply,
            Set.indicator_of_mem hωA, Pi.one_apply, smul_eq_mul, one_mul,
            hinA _ h1, hinA _ h2']
        · have h1 : tripleOutcome false false false ∉ A :=
            fun hm ↦ hωA ((hmem_iff _ rfl rfl).mp hm)
          have h2' : tripleOutcome false false true ∉ A :=
            fun hm ↦ hωA ((hmem_iff _ rfl rfl).mp hm)
          simp [dormantKernelOneTwoZeroZero, Set.indicator_of_notMem hωA, Set.mem_inter_iff,
            h1, h2']
      · have hp : (@Kernel.piecewise _ _ (cylinderEvents {0, 1}) MeasurableSpace.pi
            {ω | ω 0 = false ∧ ω 1 = false} _ measurableSet_coord12_false
            (@Kernel.const _ _ (cylinderEvents {0, 1}) MeasurableSpace.pi
              dormantKernelOneTwoZeroZero)
            ((CausalSpace.ofObs dormantObs).kernel {0, 1})) ω =
            (CausalSpace.ofObs dormantObs).kernel {0, 1} ω := by
          rw [Kernel.piecewise_apply]
          exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hω01
        rw [hp]
        exact (CausalSpace.ofObs dormantObs).kernel_inter_eq_indicator_mul {0, 1} ω hA hB
    · exact (CausalSpace.ofObs dormantObs).kernel_inter_eq_indicator_mul S ω hA hB

/-- The event $\{\omega_3 = 0\}$ (`ω 2 = false`) in `dormantCausalSpace`. -/
def dormantTargetZero : Set (Fin 3 → Bool) := {ω | ω 2 = false}

private lemma measurableSet_dormantTargetZero_cyl :
    MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {(2 : Fin 3)}]
      dormantTargetZero := by
  change MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {(2 : Fin 3)}]
    ((fun ω : Fin 3 → Bool ↦ ω 2) ⁻¹' {false})
  exact measurable_cylinderEvent_apply (Set.mem_singleton (2 : Fin 3))
    (measurableSet_singleton false)

/-- Marginal observational probability $\mathbb{P}(\omega_3 = 0) = 1 / 2$ in
`dormantCausalSpace`. -/
theorem dormantCausalSpace_obs_targetZero :
    dormantCausalSpace.obs dormantTargetZero = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  change dormantObs dormantTargetZero = ((1 / 2 : ℝ≥0) : ℝ≥0∞)
  rw [dormantObs, sum_fin3_bool]
  simp only [add_apply, smul_apply, Measure.dirac_apply, dormantTargetZero, Set.indicator_apply,
    Set.mem_ofPred_eq, tripleOutcome_two, ↓reduceIte, Pi.one_apply, smul_eq_mul, mul_one]
  norm_cast
  norm_num

/-- For every $\omega \in \{0, 1\}^3$ and every event $A \in \mathscr{H}_3$,
$K_{\{0\}}(\omega, A) = \mathbb{P}(A)$: intervening on coordinate `0` ($\mathscr{H}_1$) alone
leaves the marginal distribution on coordinate `2` ($\mathscr{H}_3$) unchanged. -/
theorem dormantCausalSpace_kernel_zero_eq_obs_on_coord3 (ω : Fin 3 → Bool)
    {A : Set (Fin 3 → Bool)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {2}] A) :
    dormantCausalSpace.kernel {0} ω A = dormantCausalSpace.obs A := by
  have h2 : ({(0 : Fin 3)} : Set (Fin 3)) ≠ {1} := by
    intro h
    have hm : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := by rw [← h]; simp
    simp at hm
  have h12 : ({(0 : Fin 3)} : Set (Fin 3)) ≠ {0, 1} := by
    intro h
    have hm : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) := by rw [h]; simp
    simp at hm
  change dormantKernel {0} ω A = dormantObs A
  dsimp [dormantKernel]
  rw [dite_eq_right h2, dite_eq_right h12, CausalSpace.ofObs_kernel_apply]
  have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
  have hmp : Measurable (patchConfig ({0} : Set (Fin 3)) ω) := by
    rw [measurable_pi_iff]; intro i; by_cases hi : i = 0
    · subst hi
      have : (fun ω' : Fin 3 → Bool ↦ patchConfig ({0} : Set (Fin 3)) ω ω' 0) = fun _ ↦ ω 0 :=
        funext fun ω' ↦ patchConfig_of_mem ω ω' (Set.mem_singleton 0)
      rw [this]; exact measurable_const
    · have : (fun ω' : Fin 3 → Bool ↦ patchConfig ({0} : Set (Fin 3)) ω ω' i) = fun ω' ↦ ω' i :=
        funext fun ω' ↦ patchConfig_of_notMem ω ω' (by simpa using hi)
      rw [this]; exact measurable_pi_apply i
  rw [Measure.map_apply hmp hAm]
  have hpre : patchConfig ({0} : Set (Fin 3)) ω ⁻¹' A = A := by
    ext ω'
    exact mem_of_measurableSet_cylinderEvents hA fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]
      exact patchConfig_of_notMem ω ω' (by simp)
  rw [hpre]

/-- Evaluation $K_2(0, \{\omega_3 = 0\}) = 1 / 4$ in `dormantCausalSpace`. -/
theorem dormantCausalSpace_kernel_one_targetZero :
    dormantCausalSpace.kernel {1} (tripleOutcome false false false) dormantTargetZero =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hp : dormantCausalSpace.kernel {1} (tripleOutcome false false false) =
      dormantKernelTwoZero := by
    change dormantKernel {1} (tripleOutcome false false false) = _
    dsimp [dormantKernel]
    simp [Kernel.piecewise_apply]
  rw [hp]
  simp only [dormantKernelTwoZero, add_apply, smul_apply, Measure.dirac_apply, dormantTargetZero,
    Set.indicator_apply, Set.mem_ofPred_eq, tripleOutcome_two, ↓reduceIte, Pi.one_apply,
    smul_eq_mul, mul_one]
  norm_cast
  norm_num

/-- Evaluation $K_{1,2}((0, 0), \{\omega_3 = 0\}) = 1 / 8$ in `dormantCausalSpace`. -/
theorem dormantCausalSpace_kernel_zero_one_targetZero :
    dormantCausalSpace.kernel {0, 1} (tripleOutcome false false false) dormantTargetZero =
      ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  have h2 : ({(0 : Fin 3), 1} : Set (Fin 3)) ≠ {1} := by
    intro h
    have hm : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := by rw [← h]; simp
    simp at hm
  have hp : dormantCausalSpace.kernel {0, 1} (tripleOutcome false false false) =
      dormantKernelOneTwoZeroZero := by
    change dormantKernel {0, 1} (tripleOutcome false false false) = _
    dsimp [dormantKernel]
    rw [dite_eq_right h2]
    simp [Kernel.piecewise_apply]
  rw [hp]
  simp [dormantKernelOneTwoZeroZero, dormantTargetZero, Set.indicator_apply]

/-- Coordinate `1` ($\mathscr{H}_2$) has an **active causal effect** on coordinate `2`
($\mathscr{H}_3$) in `dormantCausalSpace`. -/
theorem dormantCausalSpace_hasActiveCausalEffectSigma :
    dormantCausalSpace.HasActiveCausalEffectSigma {1} (cylinderEvents {2}) := by
  refine ⟨dormantTargetZero, measurableSet_dormantTargetZero_cyl,
    tripleOutcome false false false, ?_⟩
  rw [dormantCausalSpace_kernel_one_targetZero, dormantCausalSpace_obs_targetZero]
  norm_cast
  norm_num

/-- Coordinate `0` ($\mathscr{H}_1$) has a **dormant causal effect** on $\{\omega_3 = 0\}$ and on
the sub-$\sigma$-algebra $\mathscr{H}_3$ (`cylinderEvents {2}`) in `dormantCausalSpace`. -/
theorem dormantCausalSpace_hasDormantCausalEffectSigma :
    dormantCausalSpace.HasDormantCausalEffectSigma {0} (cylinderEvents {2}) := by
  refine ⟨?_, dormantTargetZero, measurableSet_dormantTargetZero_cyl, ?_, ?_⟩
  · rintro ⟨A, hA, ω, hne⟩
    exact hne (dormantCausalSpace_kernel_zero_eq_obs_on_coord3 ω hA)
  · intro hno
    have h := hno {0, 1} (tripleOutcome false false false)
    have hdiff : ({(0 : Fin 3), 1} : Set (Fin 3)) \ {0} = {1} := by
      ext i; fin_cases i <;> simp
    rw [hdiff, dormantCausalSpace_kernel_zero_one_targetZero,
      dormantCausalSpace_kernel_one_targetZero] at h
    exact absurd (ENNReal.coe_inj.mp h) (by norm_num)
  · rintro ⟨ω, hne⟩
    exact hne (dormantCausalSpace_kernel_zero_eq_obs_on_coord3 ω
      measurableSet_dormantTargetZero_cyl)

/-- After marginalising out coordinate `1` ($\Omega_2$), coordinate `0` ($\mathscr{H}_1$) has
**no causal effect** on coordinate `2` ($\mathscr{H}_3$), demonstrating that dormant and no causal
effects are not invariant under marginalisation. -/
theorem dormantCausalSpace_marginalize_hasNoCausalEffectSigma :
    let R : Set (Fin 3) := {0, 2}
    (dormantCausalSpace.marginalize R).HasNoCausalEffectSigma
      {⟨0, by simp [R]⟩} (cylinderEvents {⟨2, by simp [R]⟩}) := by
  intro R A hA S x
  have hrm : Measurable (R.domRestrict : (Fin 3 → Bool) → ∀ r : R, Bool) :=
    (measurable_restrict_cylinderEvents R).mono cylinderEvents_le_pi le_rfl
  have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
  have hpreA : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) {2}]
      (R.domRestrict ⁻¹' A) := by
    have hm : @Measurable (Fin 3 → Bool) (∀ r : R, Bool)
        (cylinderEvents {2}) (cylinderEvents {⟨2, by simp [R]⟩}) R.domRestrict := by
      rw [measurable_cylinderEvents_iff]
      intro r hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      exact measurable_cylinderEvent_apply (Set.mem_singleton (2 : Fin 3))
    exact hm hA
  let u₀ : R := ⟨0, by simp [R]⟩
  let u₂ : R := ⟨2, by simp [R]⟩
  let ω : Fin 3 → Bool := fun i ↦
    if hi : i ∈ R then x ⟨i, hi⟩ else false
  have hagree : ∀ r : R, ω r.1 = x r := fun r ↦ dite_eq_left r.2
  rw [dormantCausalSpace.marginalize_kernel_apply R S x ω (fun r _ ↦ hagree r),
    dormantCausalSpace.marginalize_kernel_apply R (S \ {u₀}) x ω (fun r _ ↦ hagree r),
    Measure.map_apply hrm hAm, Measure.map_apply hrm hAm]
  by_cases hu₂ : u₂ ∈ S
  · have hmem₁ : (2 : Fin 3) ∈ Subtype.val '' S := ⟨u₂, hu₂, rfl⟩
    have hmem₂ : (2 : Fin 3) ∈ Subtype.val '' (S \ {u₀}) :=
      ⟨u₂, ⟨hu₂, by simp [u₀, u₂]⟩, rfl⟩
    have hc₁ : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Subtype.val '' S)]
        (R.domRestrict ⁻¹' A) :=
      cylinderEvents_mono (Set.singleton_subset_iff.mpr hmem₁) _ hpreA
    have hc₂ : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Subtype.val '' (S \ {u₀}))]
        (R.domRestrict ⁻¹' A) :=
      cylinderEvents_mono (Set.singleton_subset_iff.mpr hmem₂) _ hpreA
    rw [dormantCausalSpace.kernel_apply_self _ ω hc₁,
      dormantCausalSpace.kernel_apply_self _ ω hc₂]
  · have hsub_empty : Subtype.val '' (S \ {u₀}) = (∅ : Set (Fin 3)) := by
      ext i
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      rintro ⟨j, hjR⟩ ⟨hjS, hne0⟩ rfl
      rcases hjR with rfl | rfl
      · exact hne0 rfl
      · exact hu₂ hjS
    rw [dormantCausalSpace.kernel_eq_of_eq hsub_empty ω, dormantCausalSpace.kernel_empty_apply]
    by_cases hu₀ : u₀ ∈ S
    · have himg : Subtype.val '' S = ({0} : Set (Fin 3)) := by
        ext i
        refine ⟨?_, fun hi ↦ ?_⟩
        · rintro ⟨⟨j, hjR⟩, hjS, rfl⟩
          rcases hjR with rfl | rfl
          · simp
          · exact absurd hjS hu₂
        · rcases Set.mem_singleton_iff.mp hi with rfl
          exact ⟨u₀, hu₀, rfl⟩
      rw [dormantCausalSpace.kernel_eq_of_eq himg ω]
      exact dormantCausalSpace_kernel_zero_eq_obs_on_coord3 ω hpreA
    · have himg : Subtype.val '' S = (∅ : Set (Fin 3)) := by
        ext i
        simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro ⟨j, hjR⟩ hjS rfl
        rcases hjR with rfl | rfl
        · exact hu₀ hjS
        · exact hu₂ hjS
      rw [dormantCausalSpace.kernel_eq_of_eq himg ω, dormantCausalSpace.kernel_empty_apply]

end DormantCausalEffectExample

end Papers.arxiv_2601_00507
