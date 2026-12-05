module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2603_24619.MainTheorem

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real

/-!
# Two-Outcome Spin Record Layer and Worked Finite Subset-Sum Illustration

This module formalizes the general norm-factorization criterion for internal equivalence, the
two-outcome spin system on $\mathbb{C}^2$ (Remark 14 in Section 6.10, `\label{rem:spin-example}`),
and the four-sector finite subset-sum illustration (Remark 13 in Section 6.9) of Marko Lela, *"The
Born Rule as the Unique Refinement-Stable Induced Weight on Robust Record Sectors"*
(`arXiv:2603.24619v1`), verified in Lean with standard Lean axioms.

## Main declarations

- `RecordLayer.hasInternalEquivalence_of_inducedWeight_eq`: General criterion deducing
  `L.HasInternalEquivalence` whenever `L.inducedWeight Ψ R = g ‖projectedComponent R Ψ‖` on
  `L.states` and robust record sectors.
- `spinUp`, `spinDown`, `spinUpSector`, `spinDownSector`, `spinMeasure`, `spinSupport`,
  `spinBundle`, `spinRecordLayer`, `spinRecordLayer_nondegenerate`,
  `spinRecordLayer_hasInternalEquivalence`, `spin_isAdmissibleRefinement`,
  `spin_inducedWeight_eq_norm_sq`, and `spin_normalized_born_weights`: Two-outcome spin record
  layer on `EuclideanSpace ℂ (Fin 2)` over `Fin 2 × ℝ` equipped with `Measure.count.prod volume`.
- `fourSectorShare` and `fourSectorSubsetSums_eq`: Worked finite illustration (Remark 13,
  Section 6.9) verifying that subset sums of the four-sector projected weights
  `(2 / 5, 3 / 10, 1 / 5, 1 / 10)` equal `{ (k : ℝ) / 10 | k ≤ 10 }`.

## Source correspondence

- `\label{cond:internal-equivalence}`: `RecordLayer.hasInternalEquivalence_of_inducedWeight_eq`
- Remark 14 in Section 6.10 (`\label{rem:spin-example}`): `spinUp`, `spinDown`, `spinUpSector`,
  `spinDownSector`, `spinRecordLayer`, `spinRecordLayer_nondegenerate`,
  `spinRecordLayer_hasInternalEquivalence`, `spin_isAdmissibleRefinement`,
  `spin_inducedWeight_eq_norm_sq`, and `spin_normalized_born_weights`
- Remark 13 in Section 6.9 (worked finite illustration of
  `\label{prop:local-dense-saturation-criterion}`): `fourSectorShare` and `fourSectorSubsetSums_eq`
-/

public section

namespace Papers.arxiv_2603_24619

open MeasureTheory
open scoped ENNReal InnerProductSpace

section InternalEquivalenceCriterion

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If the induced weight on an admissible Hilbert record layer `L` factors through a function
`g : ℝ → ℝ` of `‖projectedComponent R Ψ‖` on all states in `L.states` and robust record sectors,
then `L` satisfies the internal equivalence principle. -/
theorem RecordLayer.hasInternalEquivalence_of_inducedWeight_eq
    (L : RecordLayer 𝕜 H Ω) {g : ℝ → ℝ}
    (hg : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R → L.inducedWeight Ψ R = g ‖projectedComponent R Ψ‖) :
    L.HasInternalEquivalence := by
  rw [RecordLayer.hasInternalEquivalence_iff]; intro Ψ Ψ' hΨ hΨ' R R' hR hR' hEquiv
  have hMem : (‖projectedComponent R Ψ‖, (0 : ℝ)) ∈ L.binaryRefinementSet Ψ' R' :=
    (L.binaryRefinementEquiv_iff Ψ R Ψ' R').mp hEquiv ▸ L.self_zero_mem_binaryRefinementSet Ψ R
  have hSq := L.sq_add_sq_eq_of_mem_binaryRefinementSet hMem
  have hNorm : ‖projectedComponent R Ψ‖ = ‖projectedComponent R' Ψ'‖ := by
    simpa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] using hSq
  rw [hg hΨ hR, hg hΨ' hR', hNorm]

end InternalEquivalenceCriterion

section SpinExample

/-- Spin-up basis vector in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinUp : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- Spin-down basis vector in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinDown : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- One-dimensional closed subspace spanned by `spinUp` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinUpSector : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ⟨Submodule.span ℂ {spinUp}, (Submodule.span ℂ {spinUp}).isClosed_of_finiteDimensional⟩

/-- One-dimensional closed subspace spanned by `spinDown` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinDownSector : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ⟨Submodule.span ℂ {spinDown}, (Submodule.span ℂ {spinDown}).isClosed_of_finiteDimensional⟩

private lemma spinUpSector_ortho_spinDownSector :
    (spinUpSector : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ⟂
      (spinDownSector : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ( hu : u ∈ Submodule.span ℂ {spinUp} )
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp ( hv : v ∈ Submodule.span ℂ {spinDown} )
  rw [inner_smul_left, inner_smul_right]; simp [spinUp, spinDown, EuclideanSpace.inner_single_left]

private lemma spinUpSector_sup_spinDownSector : spinUpSector ⊔ spinDownSector = ⊤ := by
  rw [eq_top_iff]; intro Ψ _
  have hExp : Ψ = Ψ 0 • spinUp + Ψ 1 • spinDown := by ext i; fin_cases i <;> simp [spinUp, spinDown]
  rw [hExp, ClosedSubmodule.mem_sup]; exact subset_closure (Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton spinUp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton spinDown))))

private lemma norm_projectedComponent_span_unit {v : EuclideanSpace ℂ (Fin 2)}
    (hv : ⟪v, v⟫_ℂ = 1) (Ψ : EuclideanSpace ℂ (Fin 2)) :
    ‖projectedComponent ⟨Submodule.span ℂ {v},
      (Submodule.span ℂ {v}).isClosed_of_finiteDimensional⟩ Ψ‖ = ‖⟪v, Ψ⟫_ℂ‖ := by
  have hProj : projectedComponent ⟨Submodule.span ℂ {v},
      (Submodule.span ℂ {v}).isClosed_of_finiteDimensional⟩ Ψ = ⟪v, Ψ⟫_ℂ • v := by
    refine eq_projectedComponent_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))) fun w hw ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ( hw : w ∈ Submodule.span ℂ {v} )
    rw [inner_smul_right, inner_sub_left, inner_smul_left, hv, mul_one,
      ← inner_conj_symm Ψ v, sub_self, mul_zero]
  have hNorm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← @inner_self_eq_norm_sq ℂ (EuclideanSpace ℂ (Fin 2)) _ _ _ v, hv]; simp
  rw [hProj, norm_smul, hNorm, mul_one]

/-- Product measure `Measure.count.prod volume` on `Fin 2 × ℝ` for the spin continuation space. -/
noncomputable def spinMeasure : Measure (Fin 2 × ℝ) := Measure.count.prod volume

/-- Outcome index support `{ i : Fin 2 | EuclideanSpace.single i (1 : ℂ) ∈ R }` of `R`. -/
def spinSupport (R : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) : Set (Fin 2) :=
  { i : Fin 2 | EuclideanSpace.single i (1 : ℂ) ∈ R }

private lemma spinSupport_span_single (i : Fin 2) :
    spinSupport ⟨Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)},
      (Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}).isClosed_of_finiteDimensional⟩ =
        {i} := by
  ext j; simp only [spinSupport, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Submodule.subset_span (Set.mem_singleton _)⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h; by_contra hji
  have hj := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v j) hc
  have hi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hc; simp [hji] at hj hi

private lemma coord_eq_zero_of_not_mem_spinSupport
    {R : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))}
    (hR : R = ⊥ ∨ R = spinUpSector ∨ R = spinDownSector ∨ R = ⊤)
    {i : Fin 2} (hi : i ∉ spinSupport R) {x : EuclideanSpace ℂ (Fin 2)} (hx : x ∈ R) : x i = 0 := by
  rcases hR with rfl | rfl | rfl | rfl
  · rw [ClosedSubmodule.mem_bot] at hx; simp [hx]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ( hx : x ∈ Submodule.span ℂ {spinUp} )
    simp [spinUp, show i ≠ 0 from fun h ↦ hi (h ▸ Submodule.subset_span (Set.mem_singleton _))]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ( hx : x ∈ Submodule.span ℂ {spinDown} )
    simp [spinDown, show i ≠ 1 from fun h ↦ hi (h ▸ Submodule.subset_span (Set.mem_singleton _))]
  · exact False.elim (hi (Set.mem_univ i))

/-- Continuation bundle `{ (i, y) : Fin 2 × ℝ | i ∈ spinSupport R ∧ 0 ≤ y < ‖Ψ i‖ ^ 2 }`. -/
def spinBundle (Ψ : EuclideanSpace ℂ (Fin 2))
    (R : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) : Set (Fin 2 × ℝ) :=
  { p : Fin 2 × ℝ | p.1 ∈ spinSupport R ∧ 0 ≤ p.2 ∧ p.2 < ‖Ψ p.1‖ ^ 2 }

private lemma measurableSet_spinBundle (Ψ : EuclideanSpace ℂ (Fin 2))
    (R : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) : MeasurableSet (spinBundle Ψ R) :=
  ((MeasurableSet.of_discrete (s := spinSupport R)).preimage measurable_fst).inter
    ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_lt measurable_snd
      ((measurable_from_top (f := fun i : Fin 2 ↦ ‖Ψ i‖ ^ 2)).comp measurable_fst)))

private lemma spinMeasure_spinBundle (Ψ : EuclideanSpace ℂ (Fin 2))
    (R : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) :
    spinMeasure (spinBundle Ψ R) =
      ∑ i : Fin 2, (spinSupport R).indicator (fun j ↦ ENNReal.ofReal (‖Ψ j‖ ^ 2)) i := by
  rw [spinMeasure, Measure.prod_apply (measurableSet_spinBundle Ψ R), lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ spinSupport R
  · have hPre : Prod.mk i ⁻¹' spinBundle Ψ R = Set.Ico 0 (‖Ψ i‖ ^ 2) := by
      ext y; simp [spinBundle, hi]
    rw [hPre, Real.volume_Ico, sub_zero, Set.indicator_of_mem hi]
  · have hPre : Prod.mk i ⁻¹' spinBundle Ψ R = ∅ := by ext y; simp [spinBundle, hi]
    rw [hPre, measure_empty, Set.indicator_of_notMem hi]

/-- Admissible Hilbert record layer for the two-outcome spin system on
`EuclideanSpace ℂ (Fin 2)` with continuation space `Fin 2 × ℝ` and measure `spinMeasure`. -/
noncomputable def spinRecordLayer :
    RecordLayer ℂ (EuclideanSpace ℂ (Fin 2)) (Fin 2 × ℝ) where
  states := Set.univ
  smul_mem_states := by intro _ _ _ _; exact Set.mem_univ _
  IsRobustSector R := R = ⊥ ∨ R = spinUpSector ∨ R = spinDownSector ∨ R = ⊤
  admissibleBundles := { B : Set (Fin 2 × ℝ) | MeasurableSet B ∧ spinMeasure B ≠ ⊤ }
  bundle := spinBundle
  bundle_mem := by
    intro Ψ _ R _; refine ⟨measurableSet_spinBundle Ψ R, ?_⟩
    rw [spinMeasure_spinBundle, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
    intro i _; by_cases hi : i ∈ spinSupport R <;> simp [hi]
  valuation B := spinMeasure.real B
  valuation_nonneg := by intro B _; exact ENNReal.toReal_nonneg
  valuation_union := by
    intro B₁ B₂ hB₁ hB₂ _ hDisj; exact measureReal_union hDisj hB₂.1 hB₁.2 hB₂.2
  IsAdmissibleSplit _ R R₁ R₂ :=
    R₁ ⊔ R₂ = R ∧ (R₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ⟂
      (R₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ∧
    (R₁ = ⊥ ∨ R₁ = spinUpSector ∨ R₁ = spinDownSector ∨ R₁ = ⊤) ∧
    (R₂ = ⊥ ∨ R₂ = spinUpSector ∨ R₂ = spinDownSector ∨ R₂ = ⊤)
  bundle_subset_of_le := by intro Ψ _ R₁ R _ _ hLe p hp; exact ⟨hLe hp.1, hp.2⟩
  disjoint_of_isAdmissibleSplit := by
    intro Ψ _ R R₁ R₂ _ hSplit; rw [Set.disjoint_left]; intro p hp₁ hp₂
    have hIn := hSplit.2.1.inner_eq hp₁.1 hp₂.1; simp at hIn
  subset_union_of_isAdmissibleSplit := by
    intro Ψ _ R R₁ R₂ _ hSplit p hp
    have hSub : spinSupport R ⊆ spinSupport R₁ ∪ spinSupport R₂ := by
      intro i hi; by_contra hNot; rw [Set.mem_union, not_or] at hNot
      have hMemSup : EuclideanSpace.single i (1 : ℂ) ∈ (R₁ ⊔ R₂ : ClosedSubmodule ℂ _) :=
        hSplit.1 ▸ hi
      rw [ClosedSubmodule.mem_sup, Submodule.carrier_eq_coe,
        (R₁.toSubmodule ⊔ R₂.toSubmodule).isClosed_of_finiteDimensional.closure_eq,
        SetLike.mem_coe, Submodule.mem_sup] at hMemSup
      obtain ⟨x, hx, y, hy, hxy⟩ := hMemSup
      have hApply := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hxy
      simp [coord_eq_zero_of_not_mem_spinSupport hSplit.2.2.1 hNot.1 hx,
        coord_eq_zero_of_not_mem_spinSupport hSplit.2.2.2 hNot.2 hy] at hApply
    exact (hSub hp.1).imp (fun h ↦ ⟨h, hp.2⟩) (fun h ↦ ⟨h, hp.2⟩)

private lemma spinRecordLayer_inducedWeight_eq (Ψ : EuclideanSpace ℂ (Fin 2))
    {R : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))}
    (hR : spinRecordLayer.IsRobustSector R) :
    spinRecordLayer.inducedWeight Ψ R = ‖projectedComponent R Ψ‖ ^ 2 := by
  rw [RecordLayer.inducedWeight_def]
  change spinMeasure.real (spinBundle Ψ R) = ‖projectedComponent R Ψ‖ ^ 2
  rw [measureReal_def, spinMeasure_spinBundle, ENNReal.toReal_sum
    (fun i _ ↦ by by_cases hi : i ∈ spinSupport R <;> simp [hi]), Fin.sum_univ_two]
  rcases hR with rfl | rfl | rfl | rfl
  · have hBot : spinSupport (⊥ : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) = ∅ := by
      ext i; simp only [spinSupport, Set.mem_ofPred_eq, ClosedSubmodule.mem_bot,
        Set.mem_empty_iff_false, iff_false]
      intro h; have hApply := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) h; simp at hApply
    rw [hBot]; simp
  · rw [show spinSupport spinUpSector = {0} from spinSupport_span_single 0, spinUpSector,
      norm_projectedComponent_span_unit (by simp [spinUp])]
    simp [spinUp, EuclideanSpace.inner_single_left]
  · rw [show spinSupport spinDownSector = {1} from spinSupport_span_single 1, spinDownSector,
      norm_projectedComponent_span_unit (by simp [spinDown])]
    simp [spinDown, EuclideanSpace.inner_single_left]
  · have hTop : spinSupport (⊤ : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) = Set.univ := by
      ext i; simp [spinSupport]
    rw [hTop, projectedComponent_top]; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The two-outcome spin record layer is non-degenerate. -/
theorem spinRecordLayer_nondegenerate :
    ∃ Ψ₀ ∈ spinRecordLayer.states,
      ∃ R₀ : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)),
        spinRecordLayer.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0 := by
  refine ⟨spinUp, Set.mem_univ _, spinUpSector, Or.inr (Or.inl rfl), fun hZero ↦ ?_⟩
  rw [spinUpSector,
    projectedComponent_eq_self_of_mem (Submodule.subset_span (Set.mem_singleton spinUp))] at hZero
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hZero; simp [spinUp] at h0

/-- The two-outcome spin record layer satisfies the internal equivalence principle. -/
theorem spinRecordLayer_hasInternalEquivalence :
    spinRecordLayer.HasInternalEquivalence :=
  spinRecordLayer.hasInternalEquivalence_of_inducedWeight_eq (g := fun r ↦ r ^ 2)
    fun Ψ _ _ hR ↦ spinRecordLayer_inducedWeight_eq Ψ hR

/-- For any state `Ψ` in `EuclideanSpace ℂ (Fin 2)`, the decomposition of `⊤` into
`spinUpSector` and `spinDownSector` is an admissible orthogonal refinement in `spinRecordLayer`. -/
theorem spin_isAdmissibleRefinement (Ψ : EuclideanSpace ℂ (Fin 2)) :
    spinRecordLayer.IsAdmissibleRefinement Ψ ⊤ spinUpSector spinDownSector := by
  rw [RecordLayer.isAdmissibleRefinement_iff]
  exact ⟨spinUpSector_sup_spinDownSector, spinUpSector_ortho_spinDownSector,
    Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    spinUpSector_sup_spinDownSector, spinUpSector_ortho_spinDownSector,
    Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩

/-- For a superposition `Ψ = α • spinUp + β • spinDown`, the induced record weights of
`spinUpSector` and `spinDownSector` in `spinRecordLayer` equal `‖α‖ ^ 2` and `‖β‖ ^ 2`. -/
theorem spin_inducedWeight_eq_norm_sq {Ψ : EuclideanSpace ℂ (Fin 2)} {α β : ℂ}
    (hΨ : Ψ = α • spinUp + β • spinDown) :
    spinRecordLayer.inducedWeight Ψ spinUpSector = ‖α‖ ^ 2 ∧
      spinRecordLayer.inducedWeight Ψ spinDownSector = ‖β‖ ^ 2 := by
  rw [spinRecordLayer_inducedWeight_eq Ψ (Or.inr (Or.inl rfl)),
    spinRecordLayer_inducedWeight_eq Ψ (Or.inr (Or.inr (Or.inl rfl))),
    spinUpSector, norm_projectedComponent_span_unit (by simp [spinUp]),
    spinDownSector, norm_projectedComponent_span_unit (by simp [spinDown])]
  have h0 : ⟪spinUp, Ψ⟫_ℂ = α := by
    rw [hΨ, inner_add_right, inner_smul_right, inner_smul_right]
    simp [spinUp, spinDown, EuclideanSpace.inner_single_left]
  have h1 : ⟪spinDown, Ψ⟫_ℂ = β := by
    rw [hΨ, inner_add_right, inner_smul_right, inner_smul_right]
    simp [spinUp, spinDown, EuclideanSpace.inner_single_left]
  rw [h0, h1]; exact ⟨rfl, rfl⟩

/-- Normalized Born-rule realization on the two-outcome spin record layer for
`Ψ = α • spinUp + β • spinDown` with `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`. -/
theorem spin_normalized_born_weights {Ψ : EuclideanSpace ℂ (Fin 2)} {α β : ℂ}
    (hΨ : Ψ = α • spinUp + β • spinDown) (hNorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    spinRecordLayer.IsAdmissibleRefinement Ψ ⊤ spinUpSector spinDownSector ∧
      spinRecordLayer.inducedWeight Ψ ⊤ = 1 ∧
      spinRecordLayer.inducedWeight Ψ spinUpSector = ‖α‖ ^ 2 ∧
      spinRecordLayer.inducedWeight Ψ spinDownSector = ‖β‖ ^ 2 := by
  refine ⟨spin_isAdmissibleRefinement Ψ, ?_, spin_inducedWeight_eq_norm_sq hΨ⟩
  rw [spinRecordLayer_inducedWeight_eq Ψ (Or.inr (Or.inr (Or.inr rfl))),
    projectedComponent_top, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : Ψ 0 = α := by simp [hΨ, spinUp, spinDown]
  have h1 : Ψ 1 = β := by simp [hΨ, spinUp, spinDown]
  rw [h0, h1, hNorm]

end SpinExample

section FourSectorIllustration

/-- Projected quadratic share `w_i` for a four-sector orthogonal decomposition taking values
`4 / 10`, `3 / 10`, `2 / 10`, and `1 / 10` for `i = 0, 1, 2, 3`. -/
noncomputable def fourSectorShare : Fin 4 → ℝ
  | 0 => 4 / 10
  | 1 => 3 / 10
  | 2 => 2 / 10
  | 3 => 1 / 10

private lemma fourSectorNatWeight_subset_sums :
    Finset.image (fun A : Finset (Fin 4) ↦ ∑ i ∈ A, (4 - i.1)) Finset.univ =
      Finset.range 11 := by decide

/-- The subset sums of `fourSectorShare` across all subsets `A : Finset (Fin 4)` are precisely
`{ (k : ℝ) / 10 | k : ℕ, k ≤ 10 }`, and their full sum is `1`. -/
theorem fourSectorSubsetSums_eq :
    (∑ i : Fin 4, fourSectorShare i = 1) ∧
      ({ x : ℝ | ∃ A : Finset (Fin 4), x = ∑ i ∈ A, fourSectorShare i } =
        { x : ℝ | ∃ k : ℕ, k ≤ 10 ∧ x = (k : ℝ) / 10 }) := by
  have hEq : ∀ i : Fin 4, fourSectorShare i = ((4 - i.1 : ℕ) : ℝ) / 10 := by
    intro i; fin_cases i <;> norm_num [fourSectorShare]
  refine ⟨by rw [Fin.sum_univ_four]; norm_num [fourSectorShare], ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, rfl⟩
    have hMem : (∑ i ∈ A, (4 - i.1)) ∈ Finset.range 11 := by
      rw [← fourSectorNatWeight_subset_sums]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ A)
    refine ⟨∑ i ∈ A, (4 - i.1), Nat.lt_succ_iff.mp (Finset.mem_range.mp hMem), ?_⟩
    simp_rw [hEq, ← Finset.sum_div]; push_cast; rfl
  · rintro ⟨k, hk, rfl⟩
    have hMem : k ∈ Finset.image (fun A : Finset (Fin 4) ↦ ∑ i ∈ A, (4 - i.1)) Finset.univ := by
      rw [fourSectorNatWeight_subset_sums, Finset.mem_range]; omega
    obtain ⟨A, _, hA⟩ := Finset.mem_image.mp hMem
    refine ⟨A, ?_⟩
    simp_rw [hEq, ← Finset.sum_div]; rw [← hA]; push_cast; rfl

end FourSectorIllustration

end Papers.arxiv_2603_24619
