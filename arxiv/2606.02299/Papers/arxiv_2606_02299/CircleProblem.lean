module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.Basic

/-!
# Extremal Sign Uncertainty Problem on the Unit Circle and Upper-Half Measures

This module formalizes symmetric Borel measures on `AddCircle (1 : ℝ)`, the upper-half arc
measure supported on `[0, 1 / 2]`, the extremal sign uncertainty problem `(P1)`, basic invariance
reductions (scaling, even symmetrization, mean subtraction), and the preliminary Lebesgue $L^1$
lower bound `(1 : ℝ) / (4 * (2 * N + 1))`, following Section 1.2 and the Notation section of
Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».IsSymmetricCircleMeasure`: negation-invariant Borel measures on
  `AddCircle (1 : ℝ)`.
* `Papers.«arxiv-2606.02299».circleUpperHalfMeasure`: the upper-half measure on `ℝ` supported on
  `[0, 1 / 2]` weighting interior arcs `(0, 1 / 2)` by `1` and endpoints `{0, 1 / 2}` by `1 / 2`,
  with pushforward identity `IsSymmetricCircleMeasure.circleUpperHalfMeasure_eq` and integration
  formula `IsSymmetricCircleMeasure.integral_eq_two_mul_integral_circleUpperHalfMeasure`.
* `Papers.«arxiv-2606.02299».circleSignUncertaintyClass`,
  `Papers.«arxiv-2606.02299».circleBestSignRadius`: the extremal sign uncertainty family and
  infimum radius on `AddCircle (1 : ℝ)`.
* `Papers.«arxiv-2606.02299».circleBestSignRadius_smul`,
  `Papers.«arxiv-2606.02299».evenPart_mem_circleSignUncertaintyClass`,
  `Papers.«arxiv-2606.02299».lastSignChangeRadius_evenPart_le`,
  `Papers.«arxiv-2606.02299».subIntegral_mem_circleSignUncertaintyClass`,
  `Papers.«arxiv-2606.02299».lastSignChangeRadius_subIntegral_le`: scaling, even-part, and
  mean-subtraction reductions.
* `Papers.«arxiv-2606.02299».volume_eq_haarAddCircle_one`,
  `Papers.«arxiv-2606.02299».le_lastSignChangeRadius_volume_of_mem_circleSignUncertaintyClass`,
  `Papers.«arxiv-2606.02299».le_circleBestSignRadius_volume`: preliminary `(4 * (2 * N + 1))⁻¹`
  lower bound for Lebesgue measure on `AddCircle (1 : ℝ)`.

## Source correspondence

* Equation `\eqref{eq:symmetry-condition}` (Section 1.2 of `arXiv:2606.02299v1`):
  `IsSymmetricCircleMeasure`.
* Problem `\ref{prob:trig-polynomials}` (`(P1)`, Section 1.2):
  `circleSignUncertaintyClass`, `circleBestSignRadius`.
* Remark `\ref{rem: general remarks}` (Section 1.2, items 1–3):
  `circleBestSignRadius_smul`, `evenPart_mem_circleSignUncertaintyClass`,
  `lastSignChangeRadius_evenPart_le`, `subIntegral_mem_circleSignUncertaintyClass`,
  `lastSignChangeRadius_subIntegral_le`.
* Preliminary Lebesgue $L^1$ lower bound (Section 1.2, lines 210–217):
  `le_lastSignChangeRadius_volume_of_mem_circleSignUncertaintyClass`,
  `le_circleBestSignRadius_volume`.
* Upper-half measure `\muarc` (Notation section, lines 522–526):
  `circleUpperHalfMeasure`, `circleUpperHalfMeasure_apply`,
  `IsSymmetricCircleMeasure.circleUpperHalfMeasure_eq`,
  `IsSymmetricCircleMeasure.integral_eq_two_mul_integral_circleUpperHalfMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02299

open Set MeasureTheory
open scoped ENNReal Pointwise Polynomial

/-! ### Symmetric circle measures and upper-half measure -/

/-- A Borel measure `μ` on `AddCircle (1 : ℝ)` is symmetric (even) if `μ (-A) = μ A` for all
subsets `A ⊆ AddCircle (1 : ℝ)`. -/
def IsSymmetricCircleMeasure (μ : Measure (AddCircle (1 : ℝ))) : Prop :=
  ∀ A : Set (AddCircle (1 : ℝ)), μ (-A) = μ A

theorem isSymmetricCircleMeasure_def (μ : Measure (AddCircle (1 : ℝ))) :
    IsSymmetricCircleMeasure μ = ∀ A : Set (AddCircle (1 : ℝ)), μ (-A) = μ A :=
  rfl

@[simp, grind =]
theorem isSymmetricCircleMeasure_iff {μ : Measure (AddCircle (1 : ℝ))} :
    IsSymmetricCircleMeasure μ ↔ ∀ A : Set (AddCircle (1 : ℝ)), μ (-A) = μ A :=
  Iff.rfl

/-- Symmetry of a measure on `AddCircle (1 : ℝ)` is equivalent to `μ.IsNegInvariant`. -/
theorem isSymmetricCircleMeasure_iff_isNegInvariant {μ : Measure (AddCircle (1 : ℝ))} :
    IsSymmetricCircleMeasure μ ↔ μ.IsNegInvariant := by
  refine ⟨fun h ↦ ⟨Measure.ext fun A _ ↦ ?_⟩, fun h A ↦ ?_⟩
  · rw [Measure.neg_apply, h A]
  · exact Measure.measure_neg μ A

/-- Symmetry of a measure on `AddCircle (1 : ℝ)` is equivalent to pushforward invariance under
`Neg.neg`. -/
theorem isSymmetricCircleMeasure_iff_map_neg {μ : Measure (AddCircle (1 : ℝ))} :
    IsSymmetricCircleMeasure μ ↔ μ.map Neg.neg = μ := by
  rw [isSymmetricCircleMeasure_iff_isNegInvariant]
  exact ⟨fun _ ↦ Measure.map_neg_eq_self μ, fun h ↦ ⟨h⟩⟩

/-- To verify `IsSymmetricCircleMeasure μ`, it suffices to check `μ (-A) = μ A` on measurable
sets. -/
theorem IsSymmetricCircleMeasure.of_measurableSet {μ : Measure (AddCircle (1 : ℝ))}
    (h : ∀ A : Set (AddCircle (1 : ℝ)), MeasurableSet A → μ (-A) = μ A) :
    IsSymmetricCircleMeasure μ := by
  rw [isSymmetricCircleMeasure_iff_isNegInvariant]
  exact ⟨Measure.ext fun A hA ↦ by rw [Measure.neg_apply, h A hA]⟩

/-- Extract `Measure.IsNegInvariant` from `IsSymmetricCircleMeasure`. -/
theorem IsSymmetricCircleMeasure.isNegInvariant {μ : Measure (AddCircle (1 : ℝ))}
    (hμ : IsSymmetricCircleMeasure μ) : μ.IsNegInvariant :=
  isSymmetricCircleMeasure_iff_isNegInvariant.mp hμ

/-- Integration against a symmetric measure on `AddCircle (1 : ℝ)` is invariant under `x ↦ -x`. -/
theorem IsSymmetricCircleMeasure.integral_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (AddCircle (1 : ℝ))} (hμ : IsSymmetricCircleMeasure μ)
    (f : AddCircle (1 : ℝ) → E) :
    ∫ x, f (-x) ∂μ = ∫ x, f x ∂μ := by
  have := hμ.isNegInvariant
  exact integral_neg_eq_self f μ

/-- Standard volume on `AddCircle (1 : ℝ)` is symmetric. -/
theorem isSymmetricCircleMeasure_volume :
    IsSymmetricCircleMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  refine IsSymmetricCircleMeasure.of_measurableSet fun A hA ↦ ?_
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hA.neg,
    AddCircle.add_projection_respects_measure (1 : ℝ) (-1) hA]
  let S : Set ℝ := ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' A
  have hneg : QuotientAddGroup.mk ⁻¹' (-A) ∩ Ioc 0 (0 + 1) =
      ((-1 : ℝ) * ·) ⁻¹' (S ∩ Ico (-1) 0) := by
    ext t
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico, neg_one_mul]
    change (↑t : AddCircle (1 : ℝ)) ∈ -A ∧ _ ↔ _
    rw [Set.mem_neg, ← AddCircle.coe_neg]
    exact ⟨fun ⟨htA, ht0, ht1⟩ ↦ ⟨htA, by linarith, by linarith⟩,
      fun ⟨htA, ht1, ht0⟩ ↦ ⟨htA, by linarith, by linarith⟩⟩
  rw [hneg, Real.volume_preimage_mul_left (by norm_num)]
  norm_num
  have hae : S ∩ Ico (-1 : ℝ) 0 =ᵐ[volume] QuotientAddGroup.mk ⁻¹' A ∩ Ioc (-1) 0 :=
    Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ico_ae_eq_Ioc
  exact measure_congr hae

/-- Normalized Haar measure `AddCircle.haarAddCircle` on `AddCircle (1 : ℝ)` is symmetric. -/
theorem isSymmetricCircleMeasure_haarAddCircle :
    IsSymmetricCircleMeasure (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) := by
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  exact hvol ▸ isSymmetricCircleMeasure_volume

/-- The zero measure on `AddCircle (1 : ℝ)` is symmetric. -/
theorem isSymmetricCircleMeasure_zero :
    IsSymmetricCircleMeasure (0 : Measure (AddCircle (1 : ℝ))) := fun _ ↦ by simp

/-- Scaling a symmetric measure on `AddCircle (1 : ℝ)` preserves symmetry. -/
theorem IsSymmetricCircleMeasure.smul {μ : Measure (AddCircle (1 : ℝ))}
    (hμ : IsSymmetricCircleMeasure μ) (c : ℝ≥0∞) :
    IsSymmetricCircleMeasure (c • μ) := fun A ↦ by simp [hμ A]

/-- Adding two symmetric measures on `AddCircle (1 : ℝ)` yields a symmetric measure. -/
theorem IsSymmetricCircleMeasure.add {μ ν : Measure (AddCircle (1 : ℝ))}
    (hμ : IsSymmetricCircleMeasure μ) (hν : IsSymmetricCircleMeasure ν) :
    IsSymmetricCircleMeasure (μ + ν) := fun A ↦ by simp [hμ A, hν A]

/-- A symmetric pair of Dirac masses `δ_{x₀} + δ_{-x₀}` on `AddCircle (1 : ℝ)` is symmetric. -/
theorem isSymmetricCircleMeasure_dirac_add_dirac_neg (x₀ : AddCircle (1 : ℝ)) :
    IsSymmetricCircleMeasure (Measure.dirac x₀ + Measure.dirac (-x₀)) := by
  rw [isSymmetricCircleMeasure_iff_map_neg, Measure.map_add _ _ measurable_neg,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]

/-- The upper-half measure on `ℝ` associated to a Borel measure `μ` on `AddCircle (1 : ℝ)`,
supported on `[0, 1 / 2]`, assigning full `μ`-mass to open-arc subsets of `(0, 1 / 2)` and half
`μ`-mass to the endpoints `0` and `1 / 2`. -/
noncomputable def circleUpperHalfMeasure (μ : Measure (AddCircle (1 : ℝ))) : Measure ℝ :=
  (μ.restrict (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo 0 (1 / 2))).map
    (fun x ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) +
  (1 / 2 : ℝ≥0∞) • (μ {(0 : AddCircle (1 : ℝ))} • Measure.dirac 0 +
    μ {((1 / 2 : ℝ) : AddCircle (1 : ℝ))} • Measure.dirac (1 / 2))

theorem circleUpperHalfMeasure_def (μ : Measure (AddCircle (1 : ℝ))) :
    circleUpperHalfMeasure μ =
      (μ.restrict (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo 0 (1 / 2))).map
        (fun x ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) +
      (1 / 2 : ℝ≥0∞) • (μ {(0 : AddCircle (1 : ℝ))} • Measure.dirac 0 +
        μ {((1 / 2 : ℝ) : AddCircle (1 : ℝ))} • Measure.dirac (1 / 2)) :=
  rfl

private lemma measurableEmbedding_coe_equivIco_one :
    MeasurableEmbedding (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Ico).comp
    (AddCircle.measurableEquivIco (1 : ℝ) 0).measurableEmbedding

private lemma zero_ne_half_addCircle :
    (0 : AddCircle (1 : ℝ)) ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  have hnorm := congrArg norm h
  have hhalf : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (1 : ℝ)
  norm_num [hhalf] at hnorm

/-- Explicit evaluation formula for `circleUpperHalfMeasure μ` on any set `A ⊆ ℝ`. -/
@[simp, grind =]
theorem circleUpperHalfMeasure_apply (μ : Measure (AddCircle (1 : ℝ))) (A : Set ℝ) :
    circleUpperHalfMeasure μ A =
      μ (((↑) : ℝ → AddCircle (1 : ℝ)) '' (A ∩ Ioo 0 (1 / 2))) +
        (1 / 2 : ℝ≥0∞) * μ (((↑) : ℝ → AddCircle (1 : ℝ)) '' (A ∩ {0, 1 / 2})) := by
  rw [circleUpperHalfMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
  congr 1
  · have hmeas_open : MeasurableSet (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo 0 (1 / 2)) :=
      (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
    rw [measurableEmbedding_coe_equivIco_one.map_apply, Measure.restrict_apply' hmeas_open]
    congr 1; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨hxA, t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_, fun ⟨t, ⟨htA, ht0, ht1⟩, htx⟩ ↦ ?_⟩
    · subst htx
      have hmem : t ∈ Ico (0 : ℝ) (0 + 1) := ⟨ht0.le, by linarith⟩
      have heq : (AddCircle.equivIco (1 : ℝ) 0 (t : AddCircle (1 : ℝ)) : ℝ) = t := by
        rw [AddCircle.equivIco_coe_eq hmem]
      exact ⟨t, ⟨heq ▸ hxA, ht0, ht1⟩, rfl⟩
    · subst htx
      have hmem : t ∈ Ico (0 : ℝ) (0 + 1) := ⟨ht0.le, by linarith⟩
      have heq : (AddCircle.equivIco (1 : ℝ) 0 (t : AddCircle (1 : ℝ)) : ℝ) = t := by
        rw [AddCircle.equivIco_coe_eq hmem]
      exact ⟨heq.symm ▸ htA, t, ⟨ht0, ht1⟩, rfl⟩
  · congr 1
    classical
    let S₀ : Set (AddCircle (1 : ℝ)) := if (0 : ℝ) ∈ A then {0} else ∅
    let S₁ : Set (AddCircle (1 : ℝ)) :=
      if (1 / 2 : ℝ) ∈ A then {((1 / 2 : ℝ) : AddCircle (1 : ℝ))} else ∅
    have himg : ((↑) : ℝ → AddCircle (1 : ℝ)) '' (A ∩ {0, 1 / 2}) = S₀ ∪ S₁ := by
      ext x; dsimp only [S₀, S₁]
      split_ifs with h0 h1 h1
      · refine ⟨by rintro ⟨t, ⟨_, rfl | rfl⟩, rfl⟩; exacts [Or.inl (by simp), Or.inr rfl], ?_⟩
        rintro (hx0 | hx1)
        · exact ⟨0, ⟨h0, Or.inl rfl⟩, by simpa using hx0.symm⟩
        · exact ⟨1 / 2, ⟨h1, Or.inr rfl⟩, hx1.symm⟩
      · refine ⟨?_, ?_⟩
        · rintro ⟨t, ⟨htA, rfl | rfl⟩, rfl⟩; exacts [Or.inl (by simp), absurd htA h1]
        · rintro (hx0 | hx1); exacts [⟨0, ⟨h0, Or.inl rfl⟩, by simpa using hx0.symm⟩, hx1.elim]
      · refine ⟨?_, ?_⟩
        · rintro ⟨t, ⟨htA, rfl | rfl⟩, rfl⟩; exacts [absurd htA h0, Or.inr rfl]
        · rintro (hx0 | hx1); exacts [hx0.elim, ⟨1 / 2, ⟨h1, Or.inr rfl⟩, hx1.symm⟩]
      · refine ⟨?_, fun h ↦ h.elim False.elim False.elim⟩
        rintro ⟨t, ⟨htA, rfl | rfl⟩, rfl⟩; exacts [absurd htA h0, absurd htA h1]
    have hdisj : Disjoint S₀ S₁ := by
      dsimp only [S₀, S₁]; split_ifs
      exacts [Set.disjoint_singleton.mpr zero_ne_half_addCircle, by simp, by simp, by simp]
    have hmeas₁ : MeasurableSet S₁ := by
      dsimp only [S₁]; split_ifs <;> simp
    rw [himg, measure_union hdisj hmeas₁, Measure.dirac_apply, Measure.dirac_apply]
    congr 1
    · dsimp only [S₀]; split_ifs with h0 <;> simp [h0]
    · dsimp only [S₁]
      split_ifs with h1
      · rw [Set.indicator_of_mem h1, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem h1, mul_zero, measure_empty]

/-- `circleUpperHalfMeasure μ` vanishes outside `[0, 1 / 2]`. -/
theorem circleUpperHalfMeasure_compl_Icc_zero_half (μ : Measure (AddCircle (1 : ℝ))) :
    circleUpperHalfMeasure μ (Icc (0 : ℝ) (1 / 2))ᶜ = 0 := by
  rw [circleUpperHalfMeasure_apply]
  have h1 : (Icc (0 : ℝ) (1 / 2))ᶜ ∩ Ioo 0 (1 / 2) = ∅ := by
    ext t
    exact ⟨fun ⟨hc, ht⟩ ↦ hc ⟨ht.1.le, ht.2.le⟩, False.elim⟩
  have h2 : (Icc (0 : ℝ) (1 / 2))ᶜ ∩ {(0 : ℝ), 1 / 2} = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hc, rfl | rfl⟩ <;> exact hc (by norm_num)
  rw [h1, h2]
  simp

/-- If `μ` is a finite measure on `AddCircle (1 : ℝ)`, so is `circleUpperHalfMeasure μ`. -/
instance instIsFiniteMeasureCircleUpperHalfMeasure (μ : Measure (AddCircle (1 : ℝ)))
    [IsFiniteMeasure μ] : IsFiniteMeasure (circleUpperHalfMeasure μ) where
  measure_univ_lt_top := by
    rw [circleUpperHalfMeasure_apply]
    have hlt1 : μ (((↑) : ℝ → AddCircle (1 : ℝ)) '' (univ ∩ Ioo 0 (1 / 2))) < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ univ)
    have hlt2 : (1 / 2 : ℝ≥0∞) *
        μ (((↑) : ℝ → AddCircle (1 : ℝ)) '' (univ ∩ {0, 1 / 2})) < ⊤ :=
      ENNReal.mul_lt_top (by simp)
        ((measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ univ))
    exact ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩

/-- For a symmetric measure `μ` on `AddCircle (1 : ℝ)`, `circleUpperHalfMeasure μ` equals half the
pushforward of `μ` along `x ↦ ‖x‖`. -/
theorem IsSymmetricCircleMeasure.circleUpperHalfMeasure_eq {μ : Measure (AddCircle (1 : ℝ))}
    (hμ : IsSymmetricCircleMeasure μ) :
    circleUpperHalfMeasure μ = (1 / 2 : ℝ≥0∞) • μ.map (fun x : AddCircle (1 : ℝ) ↦ ‖x‖) := by
  ext A hA
  rw [circleUpperHalfMeasure_apply, smul_apply, smul_eq_mul,
    Measure.map_apply continuous_norm.measurable hA]
  let B : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' (A ∩ Ioo 0 (1 / 2))
  let C : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' (A ∩ {0, 1 / 2})
  have hB_meas : MeasurableSet B := by
    have hEq : B = (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) ⁻¹'
        (A ∩ Ioo 0 (1 / 2)) := by
      ext x
      simp only [B, Set.mem_image, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
      refine ⟨?_, fun ⟨hxA, hx0, hx1⟩ ↦ ⟨_, ⟨hxA, hx0, hx1⟩, AddCircle.coe_equivIco⟩⟩
      rintro ⟨t, ⟨htA, ht0, ht1⟩, rfl⟩
      have hmem : t ∈ Ico (0 : ℝ) (0 + 1) := ⟨ht0.le, by linarith⟩
      have heq : (AddCircle.equivIco (1 : ℝ) 0 (t : AddCircle (1 : ℝ)) : ℝ) = t := by
        rw [AddCircle.equivIco_coe_eq hmem]
      rw [heq]
      exact ⟨htA, ht0, ht1⟩
    rw [hEq]
    exact measurableEmbedding_coe_equivIco_one.measurable (hA.inter measurableSet_Ioo)
  have hC_meas : MeasurableSet C := by
    have hfin : C.Finite := (((Set.finite_singleton (1 / 2 : ℝ)).insert 0).subset
      Set.inter_subset_right).image ((↑) : ℝ → AddCircle (1 : ℝ))
    exact hfin.measurableSet
  have hdisj_B_negB : Disjoint B (-B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ⟨_, ht₁0, ht₁1⟩, rfl⟩ hneg
    rcases Set.mem_neg.mp hneg with ⟨t₂, ⟨_, ht₂0, ht₂1⟩, ht₂x⟩
    have hsum : ((t₁ + t₂ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_add, ht₂x, add_neg_cancel]
    have hzero := (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by linarith, by linarith⟩).mp hsum
    linarith
  have hdisj_BC : Disjoint (B ∪ -B) C := by
    rw [Set.disjoint_left]
    rintro x hxB ⟨t, ⟨_, ht⟩, htx⟩
    have hnormB : ‖x‖ ∈ Ioo (0 : ℝ) (1 / 2) := by
      rcases hxB with ⟨s, ⟨_, hs0, hs1⟩, rfl⟩ | hneg
      · rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩),
          abs_of_pos hs0]
        exact ⟨hs0, hs1⟩
      · rcases Set.mem_neg.mp hneg with ⟨s, ⟨_, hs0, hs1⟩, hsx⟩
        have hnx : ‖x‖ = ‖(s : AddCircle (1 : ℝ))‖ := by rw [← norm_neg x, ← hsx]
        rw [hnx, norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩),
          abs_of_pos hs0]
        exact ⟨hs0, hs1⟩
    subst htx
    rcases ht with rfl | rfl
    · simp at hnormB
    · have hhalf : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
        simpa using AddCircle.norm_half_period_eq (1 : ℝ)
      rw [hhalf] at hnormB
      exact lt_irrefl _ hnormB.2
  have hpre : (fun x : AddCircle (1 : ℝ) ↦ ‖x‖) ⁻¹' A = (B ∪ -B) ∪ C := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union]
    refine ⟨fun hxA ↦ ?_, fun hx ↦ ?_⟩
    · have hle : 0 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 / 2 := ⟨norm_nonneg x, norm_le_half x⟩
      rcases eq_or_lt_of_le hle.1 with h0 | h0
      · right
        have hx0 : x = 0 := norm_eq_zero.mp h0.symm
        subst hx0
        exact ⟨0, ⟨by simpa [← h0] using hxA, Or.inl rfl⟩, AddCircle.coe_zero (1 : ℝ)⟩
      · rcases eq_or_lt_of_le hle.2 with hhalf | hhalf
        · right
          exact ⟨1 / 2, ⟨hhalf ▸ hxA, Or.inr rfl⟩, (norm_eq_half_iff.mp hhalf).symm⟩
        · left
          rcases coe_norm_eq_or_eq_neg x with hpos | hneg
          · exact Or.inl ⟨‖x‖, ⟨hxA, h0, hhalf⟩, hpos⟩
          · exact Or.inr (Set.mem_neg.mpr ⟨‖x‖, ⟨hxA, h0, hhalf⟩, hneg⟩)
    · rcases hx with (⟨t, ⟨htA, ht0, ht1⟩, rfl⟩ | hneg) | ⟨t, ⟨htA, ht⟩, rfl⟩
      · rwa [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩),
          abs_of_pos ht0]
      · rcases Set.mem_neg.mp hneg with ⟨t, ⟨htA, ht0, ht1⟩, htx⟩
        have hnx : ‖x‖ = ‖(t : AddCircle (1 : ℝ))‖ := by rw [← norm_neg x, ← htx]
        rwa [hnx, norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩),
          abs_of_pos ht0]
      · rcases ht with rfl | rfl
        · simpa [AddCircle.coe_zero] using htA
        · have hhalf : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
            simpa using AddCircle.norm_half_period_eq (1 : ℝ)
          rwa [hhalf]
  rw [hpre, measure_union hdisj_BC hC_meas, measure_union hdisj_B_negB hB_meas.neg, hμ B,
    ← two_mul, mul_add, ← mul_assoc]
  have htwo : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  dsimp only [B, C]
  rw [htwo, one_mul]

/-- For a symmetric measure `μ` on `AddCircle (1 : ℝ)` and an even integrable function
`g : AddCircle (1 : ℝ) → ℝ`, the integral of `g` over `AddCircle (1 : ℝ)` equals twice the
integral of `t ↦ g ↑t` against `circleUpperHalfMeasure μ`. -/
theorem IsSymmetricCircleMeasure.integral_eq_two_mul_integral_circleUpperHalfMeasure
    {μ : Measure (AddCircle (1 : ℝ))} (hμ : IsSymmetricCircleMeasure μ)
    {g : AddCircle (1 : ℝ) → ℝ} (hg_even : ∀ x : AddCircle (1 : ℝ), g (-x) = g x)
    (hg : Integrable g μ) :
    ∫ x, g x ∂μ =
      2 * ∫ t : ℝ, g (t : AddCircle (1 : ℝ)) ∂(circleUpperHalfMeasure μ) := by
  have hg_comp_norm : ∀ x : AddCircle (1 : ℝ), g (‖x‖ : AddCircle (1 : ℝ)) = g x := fun x ↦ by
    rcases coe_norm_eq_or_eq_neg x with h | h <;> simp [h, hg_even]
  let g₀ : AddCircle (1 : ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) *
    (hg.aestronglyMeasurable.mk g x + hg.aestronglyMeasurable.mk g (-x))
  have hg₀_meas : StronglyMeasurable g₀ :=
    (hg.aestronglyMeasurable.stronglyMeasurable_mk.add
      (hg.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_neg)).const_mul _
  have hg₀_ae : g =ᵐ[μ] g₀ := by
    have hmk := hg.aestronglyMeasurable.ae_eq_mk
    have := hμ.isNegInvariant
    have hmk_neg : (fun x ↦ g (-x)) =ᵐ[μ] fun x ↦ hg.aestronglyMeasurable.mk g (-x) :=
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae_eq_comp hmk
    filter_upwards [hmk, hmk_neg] with x hx1 hx2
    simp only [g₀, ← hx1, ← hx2, hg_even x]
    ring
  obtain ⟨E, hE_sub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hg₀_ae
  let E₀ : Set (AddCircle (1 : ℝ)) := E ∪ -E
  have hE₀_meas : MeasurableSet E₀ := hE_meas.union hE_meas.neg
  have hE₀_null : μ E₀ = 0 := measure_union_null hE_null (by rw [hμ E, hE_null])
  have hG_aemeas : AEStronglyMeasurable (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ)))
      (μ.map (fun x : AddCircle (1 : ℝ) ↦ ‖x‖)) := by
    refine ⟨fun t : ℝ ↦ g₀ (t : AddCircle (1 : ℝ)),
      hg₀_meas.comp_measurable AddCircle.measurable_mk', ?_⟩
    rw [Filter.EventuallyEq, ae_iff]
    let M : Set ℝ := (Icc (0 : ℝ) (1 / 2) ∩ ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' E₀) ∪
      (Icc (0 : ℝ) (1 / 2))ᶜ
    have hM_meas : MeasurableSet M :=
      (measurableSet_Icc.inter (AddCircle.measurable_mk' hE₀_meas)).union measurableSet_Icc.compl
    have hsubM : {t : ℝ | ¬g (t : AddCircle (1 : ℝ)) = g₀ (t : AddCircle (1 : ℝ))} ⊆ M := by
      intro t ht
      by_cases htIcc : t ∈ Icc (0 : ℝ) (1 / 2)
      · exact Or.inl ⟨htIcc, Or.inl (hE_sub ht)⟩
      · exact Or.inr htIcc
    refine measure_mono_null hsubM ?_
    rw [Measure.map_apply continuous_norm.measurable hM_meas]
    have hpreM : (fun x : AddCircle (1 : ℝ) ↦ ‖x‖) ⁻¹' M ⊆ E₀ := by
      rintro x (⟨_, hxE₀⟩ | hxCompl)
      · change (‖x‖ : AddCircle (1 : ℝ)) ∈ E₀ at hxE₀
        rcases coe_norm_eq_or_eq_neg x with h | h
        · rwa [h] at hxE₀
        · rw [h] at hxE₀
          exact hxE₀.elim (fun h1 ↦ Or.inr (by simpa using h1))
            fun h2 ↦ Or.inl (by simpa using h2)
      · exact absurd ⟨norm_nonneg x, norm_le_half x⟩ hxCompl
    exact measure_mono_null hpreM hE₀_null
  rw [hμ.circleUpperHalfMeasure_eq, integral_smul_measure,
    integral_map continuous_norm.aemeasurable hG_aemeas]
  have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [smul_eq_mul, hhalf_toReal]
  simp_rw [hg_comp_norm]
  ring

/-- Continuous specialization of
`IsSymmetricCircleMeasure.integral_eq_two_mul_integral_circleUpperHalfMeasure` for finite
symmetric measures. -/
theorem IsSymmetricCircleMeasure.integral_eq_two_mul_integral_circleUpperHalfMeasure_of_continuous
    {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    (hμ : IsSymmetricCircleMeasure μ) {g : AddCircle (1 : ℝ) → ℝ}
    (hg_even : ∀ x : AddCircle (1 : ℝ), g (-x) = g x) (hg : Continuous g) :
    ∫ x, g x ∂μ =
      2 * ∫ t : ℝ, g (t : AddCircle (1 : ℝ)) ∂(circleUpperHalfMeasure μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hμ.integral_eq_two_mul_integral_circleUpperHalfMeasure hg_even
    (Integrable.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x trivial))

/-! ### Extremal sign uncertainty class, general reductions, and Lebesgue bound -/

/-- The extremal class of real trigonometric polynomials of degree at most `N` on
`AddCircle (1 : ℝ)` that are eventually nonnegative around `0` and have nonpositive `μ`-integral. -/
def circleSignUncertaintyClass (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    Set (AddCircle (1 : ℝ) → ℝ) :=
  {f | IsRealTrigPoly N f ∧ IsEventuallyNonneg 0 f ∧ ∫ x, f x ∂μ ≤ 0}

theorem circleSignUncertaintyClass_def (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleSignUncertaintyClass μ N =
      {f | IsRealTrigPoly N f ∧ IsEventuallyNonneg 0 f ∧ ∫ x, f x ∂μ ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_circleSignUncertaintyClass_iff {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {f : AddCircle (1 : ℝ) → ℝ} :
    f ∈ circleSignUncertaintyClass μ N ↔
      IsRealTrigPoly N f ∧ IsEventuallyNonneg 0 f ∧ ∫ x, f x ∂μ ≤ 0 :=
  Iff.rfl

/-- Since `AddCircle (1 : ℝ)` is bounded, membership in `circleSignUncertaintyClass μ N` reduces
to `IsRealTrigPoly N f` and `∫ x, f x ∂μ ≤ 0`. -/
theorem mem_circleSignUncertaintyClass_iff_of_addCircle {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {f : AddCircle (1 : ℝ) → ℝ} :
    f ∈ circleSignUncertaintyClass μ N ↔ IsRealTrigPoly N f ∧ ∫ x, f x ∂μ ≤ 0 :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, isEventuallyNonneg_addCircle f, h.2⟩⟩

/-- The smallest radius of last sign change among all nonzero functions in
`circleSignUncertaintyClass μ N`. -/
noncomputable def circleBestSignRadius (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) : ℝ :=
  sInf (lastSignChangeRadius 0 '' {f ∈ circleSignUncertaintyClass μ N | f ≠ 0})

theorem circleBestSignRadius_def (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleBestSignRadius μ N =
      sInf (lastSignChangeRadius 0 '' {f ∈ circleSignUncertaintyClass μ N | f ≠ 0}) :=
  rfl

/-- The constant function `-1` belongs to `circleSignUncertaintyClass μ N` for every measure `μ`
and degree `N`. -/
theorem const_neg_one_mem_circleSignUncertaintyClass (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    (fun _ : AddCircle (1 : ℝ) ↦ (-1 : ℝ)) ∈ circleSignUncertaintyClass μ N := by
  refine ⟨IsRealTrigPoly.const N (-1), isEventuallyNonneg_addCircle _, ?_⟩
  rw [integral_const]; simp [Measure.real_def]

/-- The set of nonzero functions in `circleSignUncertaintyClass μ N` is always nonempty. -/
theorem nonempty_circleSignUncertaintyClass_ne_zero (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    {f ∈ circleSignUncertaintyClass μ N | f ≠ 0}.Nonempty :=
  ⟨fun _ ↦ -1, const_neg_one_mem_circleSignUncertaintyClass μ N,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩

/-- The set of sign-change radii over nonzero functions in `circleSignUncertaintyClass μ N` is
bounded below by `0`. -/
theorem bddBelow_image_circleSignUncertaintyClass (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    BddBelow (lastSignChangeRadius 0 '' {f ∈ circleSignUncertaintyClass μ N | f ≠ 0}) :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact lastSignChangeRadius_nonneg 0 f⟩

/-- `circleBestSignRadius μ N` is always nonnegative. -/
theorem circleBestSignRadius_nonneg (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    0 ≤ circleBestSignRadius μ N :=
  Real.sInf_nonneg (by rintro _ ⟨f, _, rfl⟩; exact lastSignChangeRadius_nonneg 0 f)

/-- Every nonzero `f ∈ circleSignUncertaintyClass μ N` bounds `circleBestSignRadius μ N` from
above by `lastSignChangeRadius 0 f`. -/
theorem circleBestSignRadius_le {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {f : AddCircle (1 : ℝ) → ℝ} (hf : f ∈ circleSignUncertaintyClass μ N) (hne : f ≠ 0) :
    circleBestSignRadius μ N ≤ lastSignChangeRadius 0 f :=
  csInf_le (bddBelow_image_circleSignUncertaintyClass μ N) ⟨f, ⟨hf, hne⟩, rfl⟩

/-- `circleBestSignRadius μ N` never exceeds `1 / 2`. -/
theorem circleBestSignRadius_le_half (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleBestSignRadius μ N ≤ 1 / 2 := by
  obtain ⟨f, ⟨hf, hne⟩⟩ := nonempty_circleSignUncertaintyClass_ne_zero μ N
  exact (circleBestSignRadius_le hf hne).trans (lastSignChangeRadius_addCircle_le_half f)

/-- Universal lower-bound characterization of `circleBestSignRadius μ N`. -/
theorem le_circleBestSignRadius_iff {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ} {r : ℝ} :
    r ≤ circleBestSignRadius μ N ↔
      ∀ f ∈ circleSignUncertaintyClass μ N, f ≠ 0 → r ≤ lastSignChangeRadius 0 f := by
  rw [circleBestSignRadius_def,
    le_csInf_iff (bddBelow_image_circleSignUncertaintyClass μ N)
      ((nonempty_circleSignUncertaintyClass_ne_zero μ N).image _)]
  exact ⟨fun h f hf hne ↦ h _ ⟨f, ⟨hf, hne⟩, rfl⟩,
    fun h _ ⟨f, ⟨hf, hne⟩, hfx⟩ ↦ hfx ▸ h f hf hne⟩

/-- Monotonicity of `circleSignUncertaintyClass μ N` in the degree `N`. -/
theorem circleSignUncertaintyClass_mono {μ : Measure (AddCircle (1 : ℝ))} {N M : ℕ}
    (hNM : N ≤ M) : circleSignUncertaintyClass μ N ⊆ circleSignUncertaintyClass μ M :=
  fun _ hf ↦ ⟨hf.1.mono hNM, hf.2⟩

/-- Anti-monotonicity of `circleBestSignRadius μ N` in the degree `N`. -/
theorem circleBestSignRadius_anti {μ : Measure (AddCircle (1 : ℝ))} {N M : ℕ} (hNM : N ≤ M) :
    circleBestSignRadius μ M ≤ circleBestSignRadius μ N := by
  refine csInf_le_csInf (bddBelow_image_circleSignUncertaintyClass μ M)
    ((nonempty_circleSignUncertaintyClass_ne_zero μ N).image _) ?_
  rintro r ⟨f, ⟨hf, hne⟩, hfr⟩
  exact ⟨f, ⟨circleSignUncertaintyClass_mono hNM hf, hne⟩, hfr⟩

/-- Scaling a measure by a positive real constant leaves `circleSignUncertaintyClass` unchanged. -/
theorem circleSignUncertaintyClass_smul (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) {c : ℝ}
    (hc : 0 < c) :
    circleSignUncertaintyClass (ENNReal.ofReal c • μ) N = circleSignUncertaintyClass μ N := by
  ext f
  simp only [mem_circleSignUncertaintyClass_iff, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul, mul_nonpos_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ hle) (fun ⟨hc0, _⟩ ↦ absurd hc (not_lt.mpr hc0)),
      fun h ↦ Or.inl ⟨hc.le, h⟩⟩

/-- Scaling a measure by a positive real constant leaves `circleBestSignRadius` unchanged. -/
theorem circleBestSignRadius_smul (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    circleBestSignRadius (ENNReal.ofReal c • μ) N = circleBestSignRadius μ N := by
  rw [circleBestSignRadius_def, circleBestSignRadius_def, circleSignUncertaintyClass_smul μ N hc]

/-- For a symmetric finite measure `μ`, the even part `(f x + f (-x)) / 2` of any
`f ∈ circleSignUncertaintyClass μ N` also belongs to `circleSignUncertaintyClass μ N`. -/
theorem evenPart_mem_circleSignUncertaintyClass {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ}
    {f : AddCircle (1 : ℝ) → ℝ} (hf : f ∈ circleSignUncertaintyClass μ N) :
    (fun x ↦ (f x + f (-x)) / 2) ∈ circleSignUncertaintyClass μ N := by
  refine ⟨hf.1.evenPart, isEventuallyNonneg_addCircle _, ?_⟩
  have hint : ∫ x, (f x + f (-x)) / 2 ∂μ = ∫ x, f x ∂μ := by
    rw [integral_div 2, integral_add (hf.1.integrable μ) (hf.1.comp_neg.integrable μ),
      hμ.integral_neg f]
    ring
  exact hint ▸ hf.2.2

/-- Symmetrizing any function `f : AddCircle (1 : ℝ) → ℝ` via `x ↦ (f x + f (-x)) / 2` never
increases its radius of last sign change around `0`. -/
theorem lastSignChangeRadius_evenPart_le (f : AddCircle (1 : ℝ) → ℝ) :
    lastSignChangeRadius (0 : AddCircle (1 : ℝ)) (fun x ↦ (f x + f (-x)) / 2) ≤
      lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f := by
  refine lastSignChangeRadius_le_of_lt (lastSignChangeRadius_nonneg 0 f) fun x hx ↦ ?_
  have hx_pos := nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f) hx
  have hnx : lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f < dist 0 (-x) := by
    simpa [dist_zero_left] using hx
  have hnx_pos := nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f) hnx
  linarith

/-- If a nonzero real trigonometric polynomial `f` satisfies
`lastSignChangeRadius 0 f < 1 / 2`, its even part cannot vanish identically. -/
theorem evenPart_ne_zero_of_lastSignChangeRadius_lt_half {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (hne : f ≠ 0)
    (hr : lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f < 1 / 2) :
    (fun x ↦ (f x + f (-x)) / 2) ≠ 0 := by
  intro heven
  obtain ⟨t, ht, hft⟩ := hf.exists_Ioo_ne_zero hne hr
  have hr0 := lastSignChangeRadius_nonneg 0 f
  have hnorm_t : ‖(t : AddCircle (1 : ℝ))‖ = t := by
    rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩),
      abs_of_pos (hr0.trans_lt ht.1)]
  have hpos1 : 0 ≤ f (t : AddCircle (1 : ℝ)) :=
    nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f)
      (by simpa [dist_zero_left, hnorm_t] using ht.1)
  have hpos2 : 0 ≤ f (-(t : AddCircle (1 : ℝ))) :=
    nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f)
      (by simpa [dist_zero_left, hnorm_t] using ht.1)
  have hsum0 : (f (t : AddCircle (1 : ℝ)) + f (-(t : AddCircle (1 : ℝ)))) / 2 = 0 := by
    simpa using congrFun heven (t : AddCircle (1 : ℝ))
  exact hft (by linarith)

/-- For a probability measure `μ` on `AddCircle (1 : ℝ)`, subtracting the mean `∫ t, f t ∂μ`
maps `circleSignUncertaintyClass μ N` into itself. -/
theorem subIntegral_mem_circleSignUncertaintyClass {μ : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure μ] {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : f ∈ circleSignUncertaintyClass μ N) :
    (fun x ↦ f x - ∫ t, f t ∂μ) ∈ circleSignUncertaintyClass μ N := by
  refine ⟨hf.1.sub (IsRealTrigPoly.const N _), isEventuallyNonneg_addCircle _, ?_⟩
  rw [integral_sub (hf.1.integrable μ) (integrable_const _), integral_const]; simp

/-- Subtracting a nonpositive mean `∫ t, f t ∂μ` from `f ∈ circleSignUncertaintyClass μ N` does
not increase `lastSignChangeRadius 0`. -/
theorem lastSignChangeRadius_subIntegral_le {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {f : AddCircle (1 : ℝ) → ℝ} (hf : f ∈ circleSignUncertaintyClass μ N) :
    lastSignChangeRadius (0 : AddCircle (1 : ℝ)) (fun x ↦ f x - ∫ t, f t ∂μ) ≤
      lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f :=
  lastSignChangeRadius_anti (isEventuallyNonneg_addCircle f) fun x ↦ by linarith [hf.2.2]

/-- On `AddCircle (1 : ℝ)`, standard `volume` coincides with normalized Haar measure
`AddCircle.haarAddCircle`. -/
theorem volume_eq_haarAddCircle_one :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))

/-- Preliminary Lebesgue sign uncertainty bound: every nonzero
`f ∈ circleSignUncertaintyClass volume N` satisfies
`(1 : ℝ) / (4 * (2 * N + 1)) ≤ lastSignChangeRadius 0 f`. -/
theorem le_lastSignChangeRadius_volume_of_mem_circleSignUncertaintyClass {N : ℕ}
    {f : AddCircle (1 : ℝ) → ℝ}
    (hf : f ∈ circleSignUncertaintyClass (volume : Measure (AddCircle (1 : ℝ))) N)
    (hne : f ≠ 0) :
    (1 : ℝ) / (4 * (2 * (N : ℝ) + 1)) ≤
      lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f := by
  have hf_trig : IsRealTrigPoly N f := hf.1
  have hf_cont : Continuous f := hf_trig.continuous
  have hf_int : Integrable f := hf_trig.integrable volume
  let L1 : ℝ := ∫ x : AddCircle (1 : ℝ), |f x|
  have hL1_pos : 0 < L1 := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ abs_nonneg (f x)) hf_int.abs]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
    exact hf_cont.abs.isOpen_support.measure_pos volume ⟨x₀, abs_ne_zero.mpr hx₀⟩
  have hcoeff_le : ∀ n : ℤ,
      ‖fourierCoeff (fun y : AddCircle (1 : ℝ) ↦ (f y : ℂ)) n‖ ≤ L1 := fun n ↦ by
    rw [fourierCoeff, ← volume_eq_haarAddCircle_one]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq <| integral_congr_ae ?_)
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only
    have hfn : ‖fourier (-n) t‖ = 1 := Circle.norm_coe _
    rw [norm_smul, hfn, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsup_le : ∀ x : AddCircle (1 : ℝ), |f x| ≤ (2 * (N : ℝ) + 1) * L1 := fun x ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real (f x), hf_trig.eq_sum_fourierCoeff x]
    have hnorm_sum :
        ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            fourierCoeff (fun y : AddCircle (1 : ℝ) ↦ (f y : ℂ)) n * fourier n x‖ ≤
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), L1 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      have hfn : ‖fourier n x‖ = 1 := Circle.norm_coe _
      rw [norm_mul, hfn, mul_one]; exact hcoeff_le n
    have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    refine hnorm_sum.trans ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
  let r : ℝ := lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f
  have hr_nonneg : 0 ≤ r := lastSignChangeRadius_nonneg 0 f
  let fneg : AddCircle (1 : ℝ) → ℝ := fun x ↦ max (-f x) 0
  have hfneg_int : Integrable fneg :=
    (hf_cont.neg.max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL1_le_two_fneg : L1 ≤ 2 * ∫ x : AddCircle (1 : ℝ), fneg x := by
    have hpt : (fun x : AddCircle (1 : ℝ) ↦ |f x|) = fun x ↦ 2 * fneg x + f x := by
      ext x; simp only [fneg]
      rcases le_total 0 (f x) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
    have hint_eq : L1 = 2 * (∫ x, fneg x) + ∫ x, f x := by
      change (∫ x, |f x|) = _
      rw [hpt, integral_add (hfneg_int.const_mul 2) hf_int, integral_const_mul]
    linarith [hf.2.2]
  have hfneg_supp : fneg = (Metric.closedBall (0 : AddCircle (1 : ℝ)) r).indicator fneg := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : AddCircle (1 : ℝ)) r
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_comm, not_le] at hx
      have hpos := nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f) hx
      exact max_eq_right (by linarith)
  have hint_fneg_le : ∫ x, fneg x ≤ 2 * r * ((2 * (N : ℝ) + 1) * L1) := by
    rw [hfneg_supp, integral_indicator measurableSet_closedBall]
    refine (setIntegral_mono hfneg_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
      fun x ↦ max_le ((neg_le_abs (f x)).trans (hsup_le x)) (by positivity)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Measure.real_def, AddCircle.volume_closedBall, ENNReal.toReal_ofReal
      (le_min zero_le_one (by positivity))]
    exact min_le_right 1 (2 * r)
  have hmain : L1 ≤ (4 * (2 * (N : ℝ) + 1) * r) * L1 := by linarith
  have hprod : 1 ≤ 4 * (2 * (N : ℝ) + 1) * r :=
    le_of_mul_le_mul_right (by simpa using hmain) hL1_pos
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Preliminary Lebesgue sign uncertainty bound on the extremal constant:
`(1 : ℝ) / (4 * (2 * N + 1)) ≤ circleBestSignRadius volume N`. -/
theorem le_circleBestSignRadius_volume (N : ℕ) :
    (1 : ℝ) / (4 * (2 * (N : ℝ) + 1)) ≤
      circleBestSignRadius (volume : Measure (AddCircle (1 : ℝ))) N :=
  le_circleBestSignRadius_iff.mpr fun _ hf hne ↦
    le_lastSignChangeRadius_volume_of_mem_circleSignUncertaintyClass hf hne

end Papers.arxiv_2606_02299
