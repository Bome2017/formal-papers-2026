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

public import Papers.arxiv_2606_02299.CircleProblem
public import Papers.arxiv_2606_02299.OPUCProperties

import TauCeti.MeasureTheory.Measure.Support

/-!
# Measure Bridge from `AddCircle (1 : ℝ)` to `Circle`, Auxiliary Polynomials, and Kernel Identities

This module bridges measures and trigonometric/Laurent integrals between `AddCircle (1 : ℝ)` and
`Circle`, records the symmetric-measure `dirac (1 / 2)` counterexample to the sign claimed in
Remark `\ref{rem:properties-of-opuc-for-trivial-measures}`, and constructs the auxiliary polynomials
`opucAuxA` ($A_n$), `opucTrivialRKHSPoly`, and `opucRKHSPoly` ($P$) together with Proposition
`\ref{prop:polynomial-properties-for-trivial-measures}`, conjugation-symmetry reality of `A_{n+1}`,
and the unified Christoffel–Darboux kernel identity.

## Main declarations

* Measure pushforward & integration bridge:
  `Papers.«arxiv-2606.02299».addCircleToCircleMeasure`,
  `Papers.«arxiv-2606.02299».addCircleToCircleMeasure_apply`,
  `Papers.«arxiv-2606.02299».isSymmetricCircleMeasure_iff_addCircleToCircleMeasure_map_inv`,
  `Papers.«arxiv-2606.02299».addCircleToCircleMeasure_support`,
  `Papers.«arxiv-2606.02299».addCircleToCircleMeasure_support_encard`,
  `Papers.«arxiv-2606.02299».addCircleToCircleMeasure_support_infinite_iff`,
  `Papers.«arxiv-2606.02299».integral_addCircleToCircleMeasure`,
  `Papers.«arxiv-2606.02299».integral_laurent_addCircleToCircleMeasure`,
  `Papers.«arxiv-2606.02299».integral_norm_sq_eval_eq_circlePolyInner`,
  `Papers.«arxiv-2606.02299».isRealTrigPoly_norm_sq_eval_of_degree_le`,
  `Papers.«arxiv-2606.02299».opucPhiStar_dirac_half_addCircle`.
* Auxiliary polynomials and RKHS kernel bridge:
  `Papers.«arxiv-2606.02299».opucAuxA`,
  `Papers.«arxiv-2606.02299».opucTrivialRKHSPoly`,
  `Papers.«arxiv-2606.02299».opucRKHSPoly`,
  `Papers.«arxiv-2606.02299».circleStar_opucTrivialRKHSPoly`,
  `Papers.«arxiv-2606.02299».degree_opucTrivialRKHSPoly_of_lt_encard`,
  `Papers.«arxiv-2606.02299».norm_circleStar_opucTrivialRKHSPoly_lt`,
  `Papers.«arxiv-2606.02299».opucTrivialRKHSPoly_eval_ne_zero_of_norm_eq_one`,
  `Papers.«arxiv-2606.02299».degree_opucRKHSPoly_le`,
  `Papers.«arxiv-2606.02299».norm_circleStar_opucRKHSPoly_lt_of_norm_lt_one`,
  `Papers.«arxiv-2606.02299».opucRKHSPoly_eval_ne_zero_of_norm_le_one`,
  `Papers.«arxiv-2606.02299».opucRKHSPoly_add_circleStar`,
  `Papers.«arxiv-2606.02299».circleStar_opucAuxA_eq`,
  `Papers.«arxiv-2606.02299».opucAuxA_map_starRingEnd_eq`,
  `Papers.«arxiv-2606.02299».opucAuxA_coeff_im_eq_zero`,
  `Papers.«arxiv-2606.02299».opucRKHSPoly_christoffel_darboux`.

## Source correspondence

* Section 1.3 (`arXiv:2606.02299v1`, lines 265–272): `opucAuxA` ($A_n$).
* Section 3.3 (`arXiv:2606.02299v1`, lines 866–923): `opucTrivialRKHSPoly`, `opucRKHSPoly`,
  Proposition `\ref{prop:polynomial-properties-for-trivial-measures}`, and the Christoffel–Darboux
  expansion of `P(z) conj(P(w)) - P^*(z) conj(P^*(w))` (`\eqref{eq:reproducing-kernel-formula}`,
  `\eqref{eq:christoffel-darboux-identity-of-K}`).
* Section 3.4 (`arXiv:2606.02299v1`, lines 979, 1003–1007): `opucRKHSPoly_add_circleStar` and
  `opucAuxA_coeff_im_eq_zero`.

## Formalization Notes

* Remark `\ref{rem:properties-of-opuc-for-trivial-measures}` (`arXiv:2606.02299v1`, lines 853–855):
  `opucPhiStar_dirac_half_addCircle` exhibits a symmetric probability measure `dirac (1 / 2)` on
  `AddCircle (1 : ℝ)` whose `Circle` pushforward `dirac (-1)` violates `\Phi_1^* = (-1)^1 \Phi_1`.
-/

public section

namespace Papers.arxiv_2606_02299

open Finset MeasureTheory Polynomial
open scoped ComplexConjugate

/-! ### Measure pushforward and integral bridge between `AddCircle (1 : ℝ)` and `Circle` -/

/-- Pushforward of a Borel measure on `AddCircle (1 : ℝ)` to `Circle` along `homeomorphCircleOne`.
-/
noncomputable def addCircleToCircleMeasure (μ : Measure (AddCircle (1 : ℝ))) : Measure Circle :=
  μ.map homeomorphCircleOne

/-- Definitional unfolding of `addCircleToCircleMeasure`. -/
theorem addCircleToCircleMeasure_def (μ : Measure (AddCircle (1 : ℝ))) :
    addCircleToCircleMeasure μ = μ.map homeomorphCircleOne := by
  rfl

private lemma measurableEmbedding_homeomorphCircleOne :
    MeasurableEmbedding homeomorphCircleOne where
  injective := homeomorphCircleOne.injective
  measurable := homeomorphCircleOne.continuous.measurable
  measurableSet_image' := fun s hs ↦ by
    have himg : homeomorphCircleOne '' s = homeomorphCircleOne.symm ⁻¹' s := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using hx),
        fun hy ↦ ⟨homeomorphCircleOne.symm y, hy, by simp⟩⟩
    rw [himg]
    exact homeomorphCircleOne.symm.continuous.measurable hs

@[simp, grind =]
theorem addCircleToCircleMeasure_apply (μ : Measure (AddCircle (1 : ℝ))) (A : Set Circle) :
    addCircleToCircleMeasure μ A = μ (homeomorphCircleOne ⁻¹' A) := by
  rw [addCircleToCircleMeasure_def, measurableEmbedding_homeomorphCircleOne.map_apply]

/-- Pushforward preserves finiteness of measures on `AddCircle (1 : ℝ)`. -/
instance instIsFiniteMeasureAddCircleToCircleMeasure (μ : Measure (AddCircle (1 : ℝ)))
    [IsFiniteMeasure μ] : IsFiniteMeasure (addCircleToCircleMeasure μ) := by
  rw [addCircleToCircleMeasure_def]
  exact Measure.isFiniteMeasure_map μ homeomorphCircleOne

/-- Pushforward preserves probability measures on `AddCircle (1 : ℝ)`. -/
instance instIsProbabilityMeasureAddCircleToCircleMeasure (μ : Measure (AddCircle (1 : ℝ)))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (addCircleToCircleMeasure μ) := by
  rw [addCircleToCircleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    homeomorphCircleOne.continuous.measurable.aemeasurable).mpr inferInstance

/-- `homeomorphCircleOne` intertwines negation on `AddCircle (1 : ℝ)` with inversion on `Circle`. -/
theorem homeomorphCircleOne_neg (x : AddCircle (1 : ℝ)) :
    homeomorphCircleOne (-x) = (homeomorphCircleOne x)⁻¹ := by
  rw [homeomorphCircleOne_apply, homeomorphCircleOne_apply, show -x = (-1 : ℤ) • x by simp,
    AddCircle.toCircle_zsmul, zpow_neg_one]

/-- On `ℂ`, `homeomorphCircleOne (-x)` is the complex conjugate of `homeomorphCircleOne x`. -/
theorem coe_homeomorphCircleOne_neg (x : AddCircle (1 : ℝ)) :
    (homeomorphCircleOne (-x) : ℂ) = starRingEnd ℂ (homeomorphCircleOne x : ℂ) := by
  rw [homeomorphCircleOne_neg, Circle.coe_inv_eq_conj]

/-- `homeomorphCircleOne` sends `1 / 2 : AddCircle (1 : ℝ)` to `-1 : Circle`. -/
theorem homeomorphCircleOne_half :
    homeomorphCircleOne ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = (-1 : Circle) := by
  apply Circle.ext
  rw [homeomorphCircleOne_apply, coe_toCircle_coe_eq_exp]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]
  simp

/-- Symmetry of a Borel measure on `AddCircle (1 : ℝ)` is equivalent to inversion invariance of
its pushforward to `Circle`. -/
theorem isSymmetricCircleMeasure_iff_addCircleToCircleMeasure_map_inv
    {μ : Measure (AddCircle (1 : ℝ))} :
    IsSymmetricCircleMeasure μ ↔
      (addCircleToCircleMeasure μ).map Inv.inv = addCircleToCircleMeasure μ := by
  rw [isSymmetricCircleMeasure_iff_map_neg, addCircleToCircleMeasure_def]
  have hcomp : Inv.inv ∘ homeomorphCircleOne = homeomorphCircleOne ∘ Neg.neg := by
    ext x
    change ((homeomorphCircleOne x)⁻¹ : ℂ) = (homeomorphCircleOne (-x) : ℂ)
    rw [homeomorphCircleOne_neg, Circle.coe_inv_eq_conj]
    exact Circle.coe_inv_eq_conj (homeomorphCircleOne x)
  have hlhs : (μ.map homeomorphCircleOne).map Inv.inv =
      (μ.map Neg.neg).map homeomorphCircleOne := by
    rw [Measure.map_map continuous_inv.measurable homeomorphCircleOne.continuous.measurable,
      hcomp, ← Measure.map_map homeomorphCircleOne.continuous.measurable measurable_neg]
  rw [hlhs]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hsymm := congrArg (Measure.map homeomorphCircleOne.symm) h
  rw [Measure.map_map homeomorphCircleOne.symm.continuous.measurable
      homeomorphCircleOne.continuous.measurable,
    Measure.map_map homeomorphCircleOne.symm.continuous.measurable
      homeomorphCircleOne.continuous.measurable] at hsymm
  have hid : (homeomorphCircleOne.symm ∘ homeomorphCircleOne) = id := by
    ext x; simp
  simpa [hid] using hsymm

/-- Equivalence between `IsSymmetricCircleMeasure μ` and `IsInvInvariant` on `Circle`. -/
theorem isSymmetricCircleMeasure_iff_addCircleToCircleMeasure_isInvInvariant
    {μ : Measure (AddCircle (1 : ℝ))} :
    IsSymmetricCircleMeasure μ ↔ (addCircleToCircleMeasure μ).IsInvInvariant := by
  rw [isSymmetricCircleMeasure_iff_addCircleToCircleMeasure_map_inv]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.1⟩

/-- Support of `addCircleToCircleMeasure μ` is the image of `μ.support`. -/
theorem addCircleToCircleMeasure_support (μ : Measure (AddCircle (1 : ℝ))) :
    (addCircleToCircleMeasure μ).support = homeomorphCircleOne '' μ.support := by
  rw [addCircleToCircleMeasure_def]
  exact Measure.support_map_homeomorph μ homeomorphCircleOne

/-- Cardinality (`Set.encard`) of the support is preserved under `addCircleToCircleMeasure`. -/
theorem addCircleToCircleMeasure_support_encard (μ : Measure (AddCircle (1 : ℝ))) :
    (addCircleToCircleMeasure μ).support.encard = μ.support.encard := by
  rw [addCircleToCircleMeasure_support, homeomorphCircleOne.injective.encard_image]

/-- Infinite support is preserved under `addCircleToCircleMeasure`. -/
theorem addCircleToCircleMeasure_support_infinite_iff (μ : Measure (AddCircle (1 : ℝ))) :
    (addCircleToCircleMeasure μ).support.Infinite ↔ μ.support.Infinite := by
  rw [addCircleToCircleMeasure_support,
    Set.infinite_image_iff homeomorphCircleOne.injective.injOn]

/-- Symmetric probability measure counterexample on `AddCircle (1 : ℝ)` to
`\Phi_m^* = (-1)^m \Phi_m` in Remark `\ref{rem:properties-of-opuc-for-trivial-measures}`:
`μ₀ = Measure.dirac (1 / 2)` is a symmetric probability measure pushing forward to `dirac (-1)`
with `m = 1` and `opucPhiStar ν 1 = opucPhi ν 1 ≠ (-1) ^ 1 * opucPhi ν 1`. -/
theorem opucPhiStar_dirac_half_addCircle :
    let μ₀ : Measure (AddCircle (1 : ℝ)) := Measure.dirac ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    let ν := addCircleToCircleMeasure μ₀
    IsProbabilityMeasure μ₀ ∧ IsSymmetricCircleMeasure μ₀ ∧
      ν = Measure.dirac (-1 : Circle) ∧
      opucPhiStar ν 1 = opucPhi ν 1 ∧ opucPhiStar ν 1 ≠ (-1 : ℂ[X]) ^ 1 * opucPhi ν 1 := by
  let x₀ : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  let μ₀ : Measure (AddCircle (1 : ℝ)) := Measure.dirac x₀
  let ν := addCircleToCircleMeasure μ₀
  have hprob : IsProbabilityMeasure μ₀ := inferInstance
  have hx₀_neg : -x₀ = x₀ := by
    have hper := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))
    norm_num at hper
    simpa [x₀, AddCircle.coe_neg] using hper.symm
  have hsymm : IsSymmetricCircleMeasure μ₀ := by
    rw [isSymmetricCircleMeasure_iff_map_neg]
    dsimp [μ₀]
    rw [Measure.map_dirac' measurable_neg, hx₀_neg]
  have hν : ν = Measure.dirac (-1 : Circle) := by
    dsimp [ν, μ₀]
    rw [addCircleToCircleMeasure_def, Measure.map_dirac' homeomorphCircleOne.continuous.measurable,
      homeomorphCircleOne_half]
  have hce := opucPhiStar_dirac_neg_one
  refine ⟨hprob, hsymm, hν, ?_, ?_⟩
  · change opucPhiStar ν 1 = opucPhi ν 1
    rw [hν, hce.2.2.2.1, hce.2.2.2.2.1]
  · change opucPhiStar ν 1 ≠ (-1 : ℂ[X]) ^ 1 * opucPhi ν 1
    rw [hν]; exact hce.2.2.2.2.2

/-- Change-of-variables formula for integrals against `addCircleToCircleMeasure μ`. -/
theorem integral_addCircleToCircleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (AddCircle (1 : ℝ))) (g : Circle → E) :
    ∫ z : Circle, g z ∂(addCircleToCircleMeasure μ) =
      ∫ x : AddCircle (1 : ℝ), g (homeomorphCircleOne x) ∂μ := by
  rw [addCircleToCircleMeasure_def, measurableEmbedding_homeomorphCircleOne.integral_map]

/-- Integer powers of `homeomorphCircleOne x` in `ℂ` coincide with Fourier characters `fourier n x`.
-/
theorem fourier_eq_homeomorphCircleOne_zpow (n : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier n x = (homeomorphCircleOne x : ℂ) ^ n := by
  rw [fourier_apply, homeomorphCircleOne_apply, AddCircle.toCircle_zsmul]
  simp

/-- Integration of any Laurent polynomial over `Circle` against `addCircleToCircleMeasure μ`
equals the integral of the corresponding trigonometric polynomial over `AddCircle (1 : ℝ)`. -/
theorem integral_laurent_addCircleToCircleMeasure (μ : Measure (AddCircle (1 : ℝ)))
    (c : ℤ → ℂ) (s : Finset ℤ) :
    ∫ z : Circle, (∑ n ∈ s, c n * (z : ℂ) ^ n) ∂(addCircleToCircleMeasure μ) =
      ∫ x : AddCircle (1 : ℝ), (∑ n ∈ s, c n * fourier n x) ∂μ := by
  rw [integral_addCircleToCircleMeasure]
  simp_rw [fourier_eq_homeomorphCircleOne_zpow]

/-- Integral of `‖Q(e^{2πix})‖^2` against `μ` equals
`(circlePolyInner (addCircleToCircleMeasure μ) Q Q).re`. -/
theorem integral_norm_sq_eval_eq_circlePolyInner (μ : Measure (AddCircle (1 : ℝ)))
    [IsFiniteMeasure μ] (Q : ℂ[X]) :
    ∫ x : AddCircle (1 : ℝ), ‖Q.eval (homeomorphCircleOne x : ℂ)‖ ^ 2 ∂μ =
      (circlePolyInner (addCircleToCircleMeasure μ) Q Q).re := by
  rw [circlePolyInner_def, integral_addCircleToCircleMeasure]
  have hint : Integrable (fun x : AddCircle (1 : ℝ) ↦
      Q.eval (homeomorphCircleOne x : ℂ) *
        starRingEnd ℂ (Q.eval (homeomorphCircleOne x : ℂ))) μ := by
    have hcont : Continuous (fun x : AddCircle (1 : ℝ) ↦
        Q.eval (homeomorphCircleOne x : ℂ) *
          starRingEnd ℂ (Q.eval (homeomorphCircleOne x : ℂ))) := by
      have hQ : Continuous (fun x : AddCircle (1 : ℝ) ↦ Q.eval (homeomorphCircleOne x : ℂ)) :=
        Q.continuous.comp (continuous_subtype_val.comp homeomorphCircleOne.continuous)
      exact hQ.mul (continuous_star.comp hQ)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x trivial)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- For any complex polynomial `Q` of degree at most `d`, `x ↦ ‖Q(e^{2πix})‖^2` is a real
trigonometric polynomial of degree at most `d`. -/
theorem isRealTrigPoly_norm_sq_eval_of_degree_le {d : ℕ} {Q : ℂ[X]}
    (hQ : Q.degree ≤ (d : WithBot ℕ)) :
    IsRealTrigPoly d (fun x : AddCircle (1 : ℝ) ↦ ‖Q.eval (homeomorphCircleOne x : ℂ)‖ ^ 2) := by
  let c : ℤ → ℂ := fun n ↦
    ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
      if (j : ℤ) - (k : ℤ) = n then Q.coeff j * starRingEnd ℂ (Q.coeff k) else 0
  refine ⟨c, fun x ↦ ?_⟩
  have hQ_sum : Q = ∑ j ∈ Finset.range (d + 1), C (Q.coeff j) * X ^ j := by
    ext m
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hQ (WithBot.coe_lt_coe.mpr (Nat.lt_of_not_le hm)))
  have hnorm : ((‖Q.eval (homeomorphCircleOne x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      Q.eval (homeomorphCircleOne x : ℂ) * starRingEnd ℂ (Q.eval (homeomorphCircleOne x : ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hnorm]
  conv_lhs =>
    rw [hQ_sum, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, map_sum, map_mul, map_pow]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ j k : ℕ,
      (Q.coeff j * (homeomorphCircleOne x : ℂ) ^ j) *
        (starRingEnd ℂ (Q.coeff k) * starRingEnd ℂ (homeomorphCircleOne x : ℂ) ^ k) =
      (Q.coeff j * starRingEnd ℂ (Q.coeff k)) * fourier ((j : ℤ) - (k : ℤ)) x := fun j k ↦ by
    have h1 : (homeomorphCircleOne x : ℂ) ^ j = fourier (j : ℤ) x := by
      rw [fourier_eq_homeomorphCircleOne_zpow, zpow_natCast]
    have h2 : starRingEnd ℂ (homeomorphCircleOne x : ℂ) ^ k = fourier (-(k : ℤ)) x := by
      rw [fourier_eq_homeomorphCircleOne_zpow, zpow_neg, zpow_natCast, ← inv_pow,
        ← Circle.coe_inv_eq_conj]
      rfl
    have hadd : fourier (j : ℤ) x * fourier (-(k : ℤ)) x = fourier ((j : ℤ) - (k : ℤ)) x := by
      rw [sub_eq_add_neg, fourier_add]
    calc
      (Q.coeff j * (homeomorphCircleOne x : ℂ) ^ j) *
          (starRingEnd ℂ (Q.coeff k) * starRingEnd ℂ (homeomorphCircleOne x : ℂ) ^ k)
          = (Q.coeff j * starRingEnd ℂ (Q.coeff k)) *
              (fourier (j : ℤ) x * fourier (-(k : ℤ)) x) := by rw [h1, h2]; ring
      _ = (Q.coeff j * starRingEnd ℂ (Q.coeff k)) * fourier ((j : ℤ) - (k : ℤ)) x := by rw [hadd]
  simp_rw [hterm]
  have hrhs : ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c n * fourier n x =
      ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
        (Q.coeff j * starRingEnd ℂ (Q.coeff k)) * fourier ((j : ℤ) - (k : ℤ)) x := by
    simp only [c, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmem : (j : ℤ) - (k : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_ite_eq, ite_eq_left hmem]
  exact hrhs.symm

/-- For any complex polynomial `Q`, `x ↦ ‖Q(e^{2πix})‖^2` is a real trigonometric polynomial of
degree at most `Q.natDegree`. -/
theorem isRealTrigPoly_norm_sq_eval (Q : ℂ[X]) :
    IsRealTrigPoly Q.natDegree
      (fun x : AddCircle (1 : ℝ) ↦ ‖Q.eval (homeomorphCircleOne x : ℂ)‖ ^ 2) :=
  isRealTrigPoly_norm_sq_eval_of_degree_le degree_le_natDegree

/-! ### Auxiliary polynomials `opucAuxA`, `opucTrivialRKHSPoly`, and `opucRKHSPoly` -/

/-- Auxiliary polynomial `A_n(z; dμ)` from Section 1.3 (`arXiv:2606.02299v1`):
`(φ_n + φ_n^*) / 2` when `n < #supp(μ)`, and `(X * φ_{n-1} + φ_{n-1}^*) / 2` at `#supp(μ) = n`. -/
noncomputable def opucAuxA (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  if (n : ℕ∞) < μ.support.encard then
    C (1 / 2 : ℂ) * (opucVarphi μ n + opucVarphiStar μ n)
  else
    C (1 / 2 : ℂ) * (X * opucVarphi μ (n - 1) + opucVarphiStar μ (n - 1))

/-- Definitional unfolding of `opucAuxA`. -/
theorem opucAuxA_def (μ : Measure Circle) (n : ℕ) :
    opucAuxA μ n =
      if (n : ℕ∞) < μ.support.encard then
        C (1 / 2 : ℂ) * (opucVarphi μ n + opucVarphiStar μ n)
      else
        C (1 / 2 : ℂ) * (X * opucVarphi μ (n - 1) + opucVarphiStar μ (n - 1)) := by
  rfl

/-- When `(n : ℕ∞) < μ.support.encard`, `opucAuxA μ n = C (1 / 2) * (φ_n + φ_n^*)`. -/
theorem opucAuxA_of_lt_encard {μ : Measure Circle} {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    opucAuxA μ n = C (1 / 2 : ℂ) * (opucVarphi μ n + opucVarphiStar μ n) := by
  rw [opucAuxA_def, ite_eq_left hn]

/-- When `μ.support.encard = ((n + 1 : ℕ) : ℕ∞)`,
`opucAuxA μ (n + 1) = C (1 / 2) * (X * φ_n + φ_n^*)`. -/
theorem opucAuxA_succ_of_encard {μ : Measure Circle} {n : ℕ}
    (hn : μ.support.encard = ((n + 1 : ℕ) : ℕ∞)) :
    opucAuxA μ (n + 1) = C (1 / 2 : ℂ) * (X * opucVarphi μ n + opucVarphiStar μ n) := by
  rw [opucAuxA_def, ite_eq_right (by rw [hn]; exact lt_irrefl _)]
  simp

/-- The trivial-measure RKHS polynomial `P(z) = (1 + i) φ_n^*(z) + i z φ_n(z)` from Section 3.3. -/
noncomputable def opucTrivialRKHSPoly (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  C (1 + Complex.I) * opucVarphiStar μ n + C Complex.I * X * opucVarphi μ n

/-- Definitional unfolding of `opucTrivialRKHSPoly`. -/
theorem opucTrivialRKHSPoly_def (μ : Measure Circle) (n : ℕ) :
    opucTrivialRKHSPoly μ n =
      C (1 + Complex.I) * opucVarphiStar μ n + C Complex.I * X * opucVarphi μ n := by
  rfl

/-- The unified RKHS polynomial `P` for level `n`: `φ_{n+1}^*` if `(n + 1 : ℕ∞) < μ.support.encard`,
and `(1 + i) φ_n^* + i X φ_n` at termination `#supp(μ) = n + 1`. -/
noncomputable def opucRKHSPoly (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  if ((n + 1 : ℕ) : ℕ∞) < μ.support.encard then
    opucVarphiStar μ (n + 1)
  else
    opucTrivialRKHSPoly μ n

/-- Definitional unfolding of `opucRKHSPoly`. -/
theorem opucRKHSPoly_def (μ : Measure Circle) (n : ℕ) :
    opucRKHSPoly μ n =
      if ((n + 1 : ℕ) : ℕ∞) < μ.support.encard then
        opucVarphiStar μ (n + 1)
      else
        opucTrivialRKHSPoly μ n := by
  rfl

/-- When `((n + 1 : ℕ) : ℕ∞) < μ.support.encard`, `opucRKHSPoly μ n = opucVarphiStar μ (n + 1)`. -/
theorem opucRKHSPoly_of_succ_lt_encard {μ : Measure Circle} {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    opucRKHSPoly μ n = opucVarphiStar μ (n + 1) := by
  rw [opucRKHSPoly_def, ite_eq_left hn]

/-- When `μ.support.encard = ((n + 1 : ℕ) : ℕ∞)`,
`opucRKHSPoly μ n = opucTrivialRKHSPoly μ n`. -/
theorem opucRKHSPoly_of_encard_succ {μ : Measure Circle} {n : ℕ}
    (hn : μ.support.encard = ((n + 1 : ℕ) : ℕ∞)) :
    opucRKHSPoly μ n = opucTrivialRKHSPoly μ n := by
  rw [opucRKHSPoly_def, ite_eq_right (by rw [hn]; exact lt_irrefl _)]

private lemma degree_opucVarphi_le (μ : Measure Circle) (n : ℕ) :
    (opucVarphi μ n).degree ≤ (n : WithBot ℕ) := by
  rw [opucVarphi_def]
  exact (degree_mul_le _ _).trans (by simpa using add_le_add degree_C_le (degree_opucPhi μ n).le)

/-- Reversal identity for `opucTrivialRKHSPoly` (Proposition
`\ref{prop:polynomial-properties-for-trivial-measures}` part (i)):
`P^*(z) = (1 - i) z φ_n(z) - i φ_n^*(z)`. -/
theorem circleStar_opucTrivialRKHSPoly (μ : Measure Circle) (n : ℕ) :
    circleStar (n + 1) (opucTrivialRKHSPoly μ n) =
      C (1 - Complex.I) * X * opucVarphi μ n - C Complex.I * opucVarphiStar μ n := by
  rw [opucTrivialRKHSPoly_def, circleStar_add, circleStar_C_mul, mul_assoc (C Complex.I),
    circleStar_C_mul, circleStar_succ_X_mul,
    circleStar_succ_of_degree_le (degree_opucVarphiStar_le μ n),
    opucVarphiStar_def μ n, circleStar_circleStar (degree_opucVarphi_le μ n)]
  have hc1 : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by
    apply Complex.ext <;> simp
  have hc2 : starRingEnd ℂ Complex.I = -Complex.I := by simp
  rw [hc1, hc2, ← opucVarphiStar_def, map_neg, neg_mul, sub_eq_add_neg]
  ring

/-- Degree of `opucTrivialRKHSPoly μ n` is `n + 1` whenever `(n : ℕ∞) < μ.support.encard`
(Proposition `\ref{prop:polynomial-properties-for-trivial-measures}` part (i)). -/
theorem degree_opucTrivialRKHSPoly_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (opucTrivialRKHSPoly μ n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  have hdeg_left : (C (1 + Complex.I) * opucVarphiStar μ n).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    (degree_mul_le _ _).trans_lt (by
      have h1 : (C (1 + Complex.I)).degree + (opucVarphiStar μ n).degree ≤
          0 + (n : WithBot ℕ) := add_le_add degree_C_le (degree_opucVarphiStar_le μ n)
      exact h1.trans_lt (by
        rw [zero_add]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
  have hdeg_right : (C Complex.I * X * opucVarphi μ n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [mul_assoc, degree_mul, degree_mul, degree_C Complex.I_ne_zero, degree_X,
      degree_opucVarphi_of_lt_encard hn]
    simp [Nat.cast_add, add_comm]
  rw [opucTrivialRKHSPoly_def,
    degree_add_eq_right_of_degree_lt (hdeg_left.trans_eq hdeg_right.symm), hdeg_right]

/-- `natDegree` of `opucTrivialRKHSPoly μ n` is `n + 1` whenever `(n : ℕ∞) < μ.support.encard`. -/
theorem natDegree_opucTrivialRKHSPoly_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (opucTrivialRKHSPoly μ n).natDegree = n + 1 :=
  natDegree_eq_of_degree_eq_some (degree_opucTrivialRKHSPoly_of_lt_encard hn)

/-- Exact Christoffel–Darboux numerator identity for `opucTrivialRKHSPoly μ n`. -/
theorem opucTrivialRKHSPoly_cd_numer (μ : Measure Circle) (n : ℕ) (z w : ℂ) :
    (opucTrivialRKHSPoly μ n).eval z * starRingEnd ℂ ((opucTrivialRKHSPoly μ n).eval w) -
        (circleStar (n + 1) (opucTrivialRKHSPoly μ n)).eval z *
          starRingEnd ℂ ((circleStar (n + 1) (opucTrivialRKHSPoly μ n)).eval w) =
      (opucVarphiStar μ n).eval z * starRingEnd ℂ ((opucVarphiStar μ n).eval w) -
        z * starRingEnd ℂ w *
          ((opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w)) := by
  rw [circleStar_opucTrivialRKHSPoly, opucTrivialRKHSPoly_def]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, map_one, map_sub, map_add,
    map_mul, Complex.conj_I]
  ring

/-- Hermite–Biehler inequality on `‖z‖ < 1` for `opucTrivialRKHSPoly μ n` (Proposition
`\ref{prop:polynomial-properties-for-trivial-measures}` part (ii)). -/
theorem norm_circleStar_opucTrivialRKHSPoly_lt {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(circleStar (n + 1) (opucTrivialRKHSPoly μ n)).eval z‖ <
      ‖(opucTrivialRKHSPoly μ n).eval z‖ := by
  have hnum := congrArg Complex.re (opucTrivialRKHSPoly_cd_numer μ n z z)
  have hterm : ∀ u : ℂ, (u * starRingEnd ℂ u).re = ‖u‖ ^ 2 := fun u ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hz_term : (z * starRingEnd ℂ z *
      ((opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval z))).re =
      ‖z‖ ^ 2 * ‖(opucVarphi μ n).eval z‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.sub_re, Complex.sub_re, hterm, hterm, hterm, hz_term] at hnum
  have hstrict : ‖z‖ ^ 2 * ‖(opucVarphi μ n).eval z‖ ^ 2 <
      ‖(opucVarphiStar μ n).eval z‖ ^ 2 := by
    have hz_sq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have h0 : (opucVarphi μ 0).eval z = (opucVarphiStar μ 0).eval z := by
        rw [opucVarphiStar_eq_mul_opucPhiStar, opucPhiStar_zero, opucVarphi_eval, opucPhi_zero]
        simp
      have hpos : 0 < ‖(opucVarphiStar μ 0).eval z‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (opucVarphiStar_eval_ne_zero_of_norm_le_one hn hz.le))
      rw [h0]
      nlinarith
    · have hhb := norm_opucVarphi_eval_lt_norm_opucVarphiStar_eval hn1 hn hz
      have hsq : ‖(opucVarphi μ n).eval z‖ ^ 2 < ‖(opucVarphiStar μ n).eval z‖ ^ 2 :=
        pow_lt_pow_left₀ hhb (norm_nonneg _) (by norm_num)
      nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖(opucVarphi μ n).eval z‖]
  have hsq_P : ‖(circleStar (n + 1) (opucTrivialRKHSPoly μ n)).eval z‖ ^ 2 <
      ‖(opucTrivialRKHSPoly μ n).eval z‖ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_P

/-- `opucTrivialRKHSPoly μ n` has no zeros on the unit circle `‖z‖ = 1` whenever
`(n : ℕ∞) < μ.support.encard` (Proposition `\ref{prop:polynomial-properties-for-trivial-measures}`
part (iii)). -/
theorem opucTrivialRKHSPoly_eval_ne_zero_of_norm_eq_one {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {z : ℂ} (hz : ‖z‖ = 1) :
    (opucTrivialRKHSPoly μ n).eval z ≠ 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hconj_inv : (starRingEnd ℂ z)⁻¹ = z := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    exact inv_eq_of_mul_eq_one_left (mul_comm z _ ▸ hmul)
  have hstar_norm : ‖(opucVarphiStar μ n).eval z‖ = ‖(opucVarphi μ n).eval z‖ := by
    rw [opucVarphiStar_def, eval_circleStar_eq_pow_mul_conj_eval n (degree_opucVarphi_le μ n) hz0,
      hconj_inv, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_conj]
  have hpos : 0 < ‖(opucVarphiStar μ n).eval z‖ :=
    norm_pos_iff.mpr (opucVarphiStar_eval_ne_zero_of_norm_le_one hn hz.le)
  have hnorm_one_add_I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hlt : ‖Complex.I * z * (opucVarphi μ n).eval z‖ <
      ‖(1 + Complex.I) * (opucVarphiStar μ n).eval z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, hz, one_mul, one_mul, ← hstar_norm,
      norm_mul, hnorm_one_add_I]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    nlinarith
  intro hzero
  simp only [opucTrivialRKHSPoly_def, eval_add, eval_mul, eval_C, eval_X] at hzero
  have heq : (1 + Complex.I) * (opucVarphiStar μ n).eval z =
      -(Complex.I * z * (opucVarphi μ n).eval z) := eq_neg_of_add_eq_zero_left hzero
  have hnorm_eq := congrArg norm heq
  rw [norm_neg] at hnorm_eq
  linarith

/-! ### Unified properties of `opucRKHSPoly` and `opucAuxA` -/

/-- `opucRKHSPoly μ n` has degree at most `n + 1`. -/
theorem degree_opucRKHSPoly_le (μ : Measure Circle) (n : ℕ) :
    (opucRKHSPoly μ n).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [opucRKHSPoly_def]
  split_ifs
  · exact degree_opucVarphiStar_le μ (n + 1)
  · rw [opucTrivialRKHSPoly_def]
    refine (degree_add_le _ _).trans (max_le ?_ ?_)
    · exact (degree_mul_le _ _).trans (by
        have h1 : (C (1 + Complex.I)).degree + (opucVarphiStar μ n).degree ≤
            0 + (n : WithBot ℕ) := add_le_add degree_C_le (degree_opucVarphiStar_le μ n)
        exact h1.trans (by
          rw [zero_add]
          exact WithBot.coe_le_coe.mpr (Nat.le_succ n)))
    · exact (degree_mul_le _ _).trans (by
        have hcx : (C Complex.I).degree + (X : ℂ[X]).degree ≤ (1 : WithBot ℕ) := by
          simp
        have h2 : (C Complex.I * X).degree + (opucVarphi μ n).degree ≤
            (1 : WithBot ℕ) + (n : WithBot ℕ) :=
          add_le_add ((degree_mul_le _ _).trans hcx) (degree_opucVarphi_le μ n)
        exact h2.trans_eq (by rw [add_comm]; simp [Nat.cast_add]))

/-- Unified Hermite–Biehler inequality on `‖z‖ < 1` for `opucRKHSPoly μ n` whenever
`((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem norm_circleStar_opucRKHSPoly_lt_of_norm_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(circleStar (n + 1) (opucRKHSPoly μ n)).eval z‖ < ‖(opucRKHSPoly μ n).eval z‖ := by
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard
  · rw [opucRKHSPoly_of_succ_lt_encard hlt, opucVarphiStar_def,
      circleStar_circleStar (degree_opucVarphi_le μ (n + 1)), ← opucVarphiStar_def]
    exact norm_opucVarphi_eval_lt_norm_opucVarphiStar_eval (Nat.le_add_left 1 n) hlt hz
  · have hn_lt : (n : ℕ∞) < μ.support.encard :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hn
    rw [opucRKHSPoly_def, ite_eq_right hlt]
    exact norm_circleStar_opucTrivialRKHSPoly_lt hn_lt hz

/-- Nonvanishing of `opucRKHSPoly μ n` on `‖z‖ ≤ 1` whenever
`((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucRKHSPoly_eval_ne_zero_of_norm_le_one {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (opucRKHSPoly μ n).eval z ≠ 0 := by
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard
  · rw [opucRKHSPoly_of_succ_lt_encard hlt]
    exact opucVarphiStar_eval_ne_zero_of_norm_le_one hlt hz
  · have hn_lt : (n : ℕ∞) < μ.support.encard :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hn
    rw [opucRKHSPoly_def, ite_eq_right hlt]
    rcases lt_or_eq_of_le hz with hz_lt | hz_eq
    · intro h0
      have hlt_norm := norm_circleStar_opucTrivialRKHSPoly_lt hn_lt hz_lt
      rw [h0, norm_zero] at hlt_norm
      linarith [norm_nonneg ((circleStar (n + 1) (opucTrivialRKHSPoly μ n)).eval z)]
    · exact opucTrivialRKHSPoly_eval_ne_zero_of_norm_eq_one hn_lt hz_eq

/-- On `Circle`, `opucRKHSPoly μ n` never vanishes whenever
`((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucRKHSPoly_eval_ne_zero_circle {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) (z : Circle) :
    (opucRKHSPoly μ n).eval (z : ℂ) ≠ 0 :=
  opucRKHSPoly_eval_ne_zero_of_norm_le_one hn (Circle.norm_coe z).le

/-- Fundamental identity `P + P^* = 2 * A_{n+1}` linking `opucRKHSPoly μ n` and `opucAuxA μ (n + 1)`
whenever `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucRKHSPoly_add_circleStar {μ : Measure Circle}
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    opucRKHSPoly μ n + circleStar (n + 1) (opucRKHSPoly μ n) =
      C (2 : ℂ) * opucAuxA μ (n + 1) := by
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard
  · rw [opucRKHSPoly_of_succ_lt_encard hlt, opucAuxA_of_lt_encard hlt,
      opucVarphiStar_def, circleStar_circleStar (degree_opucVarphi_le μ (n + 1)),
      ← opucVarphiStar_def, ← mul_assoc, ← C_mul]
    norm_num; ring
  · have heq : μ.support.encard = ((n + 1 : ℕ) : ℕ∞) := le_antisymm (not_lt.mp hlt) hn
    rw [opucRKHSPoly_of_encard_succ heq, opucAuxA_succ_of_encard heq,
      circleStar_opucTrivialRKHSPoly, opucTrivialRKHSPoly_def, ← mul_assoc, ← C_mul]
    have htwo : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [htwo, map_one, one_mul]
    calc
      C (1 + Complex.I) * opucVarphiStar μ n + C Complex.I * X * opucVarphi μ n +
          (C (1 - Complex.I) * X * opucVarphi μ n - C Complex.I * opucVarphiStar μ n)
          = (C (1 + Complex.I) - C Complex.I) * opucVarphiStar μ n +
              (C (1 - Complex.I) + C Complex.I) * X * opucVarphi μ n := by ring
      _ = X * opucVarphi μ n + opucVarphiStar μ n := by
          rw [← C_sub, ← C_add]
          have h1 : (1 + Complex.I) - Complex.I = 1 := by ring
          have h2 : (1 - Complex.I) + Complex.I = 1 := by ring
          rw [h1, h2, map_one, one_mul, one_mul, add_comm]

/-- `opucAuxA μ (n + 1)` equals `(P + P^*) / 2` whenever
`((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucAuxA_succ_eq_of_le_encard {μ : Measure Circle}
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    opucAuxA μ (n + 1) =
      C (1 / 2 : ℂ) * (opucRKHSPoly μ n + circleStar (n + 1) (opucRKHSPoly μ n)) := by
  rw [opucRKHSPoly_add_circleStar hn, ← mul_assoc, ← C_mul]
  norm_num

/-- `opucAuxA μ (n + 1)` is self-reciprocal:
`circleStar (n + 1) (opucAuxA μ (n + 1)) = opucAuxA μ (n + 1)`
whenever `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem circleStar_opucAuxA_eq {μ : Measure Circle}
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    circleStar (n + 1) (opucAuxA μ (n + 1)) = opucAuxA μ (n + 1) := by
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  rw [opucAuxA_succ_eq_of_le_encard hn, circleStar_C_mul, circleStar_add,
    circleStar_circleStar (degree_opucRKHSPoly_le μ n), add_comm, hhalf]

/-- Under conjugation invariance `μ.map Inv.inv = μ` and `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`,
`opucAuxA μ (n + 1)` is fixed by coefficientwise complex conjugation. -/
theorem opucAuxA_map_starRingEnd_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    (opucAuxA μ (n + 1)).map (starRingEnd ℂ) = opucAuxA μ (n + 1) := by
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard
  · rw [opucAuxA_of_lt_encard hlt, Polynomial.map_mul, map_C, Polynomial.map_add,
      opucVarphi_map_starRingEnd_eq hinv hlt, opucVarphiStar_map_starRingEnd_eq hinv hlt, hhalf]
  · have heq : μ.support.encard = ((n + 1 : ℕ) : ℕ∞) := le_antisymm (not_lt.mp hlt) hn
    have hn_lt : (n : ℕ∞) < μ.support.encard :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hn
    rw [opucAuxA_succ_of_encard heq, Polynomial.map_mul, map_C, Polynomial.map_add,
      Polynomial.map_mul, map_X, opucVarphi_map_starRingEnd_eq hinv hn_lt,
      opucVarphiStar_map_starRingEnd_eq hinv hn_lt, hhalf]

/-- Under conjugation invariance `μ.map Inv.inv = μ` and `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`,
every coefficient of `opucAuxA μ (n + 1)` is real. -/
theorem opucAuxA_coeff_im_eq_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) (k : ℕ) :
    ((opucAuxA μ (n + 1)).coeff k).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa [coeff_map] using
    congrArg (fun p : ℂ[X] ↦ p.coeff k) (opucAuxA_map_starRingEnd_eq hinv hn)

/-- Unified Christoffel–Darboux kernel identity (`\eqref{eq:reproducing-kernel-formula}` and
`\eqref{eq:christoffel-darboux-identity-of-K}`): for `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`
and all `z, w : ℂ`, `P(z) conj(P(w)) - P^*(z) conj(P^*(w))` equals
`(1 - conj(w) * z) * ∑ j ≤ n, φ_j(z) conj(φ_j(w))`. -/
theorem opucRKHSPoly_christoffel_darboux {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) (z w : ℂ) :
    (opucRKHSPoly μ n).eval z * starRingEnd ℂ ((opucRKHSPoly μ n).eval w) -
        (circleStar (n + 1) (opucRKHSPoly μ n)).eval z *
          starRingEnd ℂ ((circleStar (n + 1) (opucRKHSPoly μ n)).eval w) =
      (1 - starRingEnd ℂ w * z) *
        ∑ j ∈ Finset.range (n + 1),
          (opucVarphi μ j).eval z * starRingEnd ℂ ((opucVarphi μ j).eval w) := by
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard
  · rw [opucRKHSPoly_of_succ_lt_encard hlt, opucVarphiStar_def,
      circleStar_circleStar (degree_opucVarphi_le μ (n + 1)), ← opucVarphiStar_def]
    exact (opuc_christoffel_darboux hlt z w).symm
  · have hn_lt : (n : ℕ∞) < μ.support.encard :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hn
    rw [opucRKHSPoly_def, ite_eq_right hlt, opucTrivialRKHSPoly_cd_numer, Finset.sum_range_succ,
      mul_add]
    have hcd := (opuc_christoffel_darboux hn_lt z w).symm
    calc
      (opucVarphiStar μ n).eval z * starRingEnd ℂ ((opucVarphiStar μ n).eval w) -
          z * starRingEnd ℂ w *
            ((opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w))
          = ((opucVarphiStar μ n).eval z * starRingEnd ℂ ((opucVarphiStar μ n).eval w) -
              (opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w)) +
            (1 - starRingEnd ℂ w * z) *
              ((opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w)) := by ring
      _ = (1 - starRingEnd ℂ w * z) *
            ∑ j ∈ Finset.range n,
              (opucVarphi μ j).eval z * starRingEnd ℂ ((opucVarphi μ j).eval w) +
            (1 - starRingEnd ℂ w * z) *
              ((opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w)) := by rw [hcd]

end Papers.arxiv_2606_02299
