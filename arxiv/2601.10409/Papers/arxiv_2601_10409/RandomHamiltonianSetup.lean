module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2601_10409.InverseSpeedLimit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Random Hamiltonian Eigenvalue Model, Effective Dimension, and Exit-Time Concentration

This module formalizes the probabilistic random-Hamiltonian setup, initial-state families,
effective dimension, Hoeffding concentration, and high-probability exit-time and short-time
separation bounds of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence time in
closed quantum systems"* (`arXiv:2601.10409v3`, Supplemental Material):

1. **Canonical i.i.d. uniform `[-1, 1]` eigenvalue model**: `IsUniformEigenvalues`,
   `uniformCubeMeasure d`, `isUniformEigenvalues_uniformCubeMeasure`,
   `IsUniformEigenvalues.hasLaw_uniformCubeMeasure`, sub-indexing/permutation invariance, and
   unitary eigenbasis bridges for `exitTime` and `recTime`.
2. **Initial states and effective dimension**: `uniformSuperpositionVec`,
   `uniformSuperpositionPureState`, `effectiveDimension`, `smallEffDimStateVec`,
   `permutedSmallEffDimStateVec`, and the identities/upper bound of .
3. **Hoeffding's inequality (Proposition S3)**: sub-Gaussian proof of `hoeffding_ineq_sharp`
   and `hoeffding_ineq`.
4. **Moment and exit-time concentration (Propositions S6 and S2)**: `goodMomentEvent`,
   `prop_eff_support_hk`, and `prop_texit_bound`.
5. **Short-time separation up to `T = √2 / 9` (Propositions S4 and S7)**: `prop_200_separation`,
   `prop_200`, `prop_200_eta`, and `counterexample_prop200_exitTime_lt` at `d = 800, ε = 1 / 10`.

## Main declarations

* `IsUniformEigenvalues`, `uniformCubeMeasure`, `isUniformEigenvalues_uniformCubeMeasure`,
  `uniformSuperpositionVec`, `uniformSuperpositionPureState`, `effectiveDimension`,
  `smallEffDimStateVec`, `permutedSmallEffDimStateVec`, `hoeffding_ineq_sharp`, `hoeffding_ineq`,
  `goodMomentEvent`, `prop_eff_support_hk`, `prop_texit_bound`, `prop_200_separation`, `prop_200`,
  `prop_200_eta`, `counterexample_prop200_exitTime_lt`.

## Source correspondence

*  (`PRL_supplement.tex:167-169`) ↔ `uniformSuperpositionVec`,
  `uniformSuperpositionPureState`.
*  (`PRL_supplement.tex:186-227`) ↔ `goodMomentEvent`, `prop_texit_bound`.
*  (`PRL_supplement.tex:207-212`, display `209-211`) ↔
  `hoeffding_ineq_sharp`, `hoeffding_ineq`.
*  (`PRL_supplement.tex:229-235`) ↔ `prop_200_separation`, `prop_200`,
  `counterexample_prop200_exitTime_lt`.
* ,  (`PRL_supplement.tex:420-422, 426-437`) ↔
  `effectiveDimension`, `smallEffDimStateVec`, `permutedSmallEffDimStateVec`,
  `effectiveDimension_smallEffDimStateVec`, `effectiveDimension_smallEffDimStateVec_lt`.
*  (`PRL_supplement.tex:451-463`) ↔ `prop_eff_support_hk`.
*  (`PRL_supplement.tex:465-471`) ↔ `prop_200_eta_separation`, `prop_200_eta`.

## Formalization notes

* Propositions S4 (, `PRL_supplement.tex:229-231`) and S7 (,
  `PRL_supplement.tex:465-467`) in `arXiv:2601.10409v3`: at `t = t_exit(ε)` continuity gives
  `d_tr(ψ₀, ψ_t) = ε`, so strict separation holds on `(t_exit(ε), T]`; moreover, under `ε < 1 / 9`
  alone, `t_exit(ε) < T = √2 / 9` fails with high probability at `d = 800, ε = 1 / 10`
  (`counterexample_prop200_exitTime_lt`). Both hold for `0 < ε ≤ 1 / (9 * √10)`.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### 1. Canonical i.i.d. Uniform `[-1, 1]` Eigenvalue Model and Eigenbasis Bridges -/

section UniformEigenvalueModel

/-- Predicate stating that `lam : Ω → Fin d → ℝ` is a family of mutually independent random
variables under `P`, each uniformly distributed on `[-1, 1]` (`PRL_supplement.tex:166`). -/
def IsUniformEigenvalues {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (lam : Ω → Fin d → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (fun k ω ↦ lam ω k) P ∧
    ∀ k : Fin d,
      MeasureTheory.pdf.IsUniform (fun ω ↦ lam ω k) (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume

theorem isUniformEigenvalues_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (lam : Ω → Fin d → ℝ) :
    IsUniformEigenvalues P lam = (ProbabilityTheory.iIndepFun (fun k ω ↦ lam ω k) P ∧
      ∀ k : Fin d, MeasureTheory.pdf.IsUniform (fun ω ↦ lam ω k)
        (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume) := by rfl

@[simp] theorem isUniformEigenvalues_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} :
    IsUniformEigenvalues P lam ↔ ProbabilityTheory.iIndepFun (fun k ω ↦ lam ω k) P ∧
      ∀ k : Fin d, MeasureTheory.pdf.IsUniform (fun ω ↦ lam ω k)
        (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume := by rfl

theorem IsUniformEigenvalues.iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam) :
    ProbabilityTheory.iIndepFun (fun k ω ↦ lam ω k) P := h.1

theorem IsUniformEigenvalues.isUniform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam)
    (k : Fin d) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ lam ω k) (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume :=
  h.2 k

/-- Any measure supporting `IsUniformEigenvalues P lam` is a probability measure. -/
theorem IsUniformEigenvalues.isProbabilityMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam) :
    MeasureTheory.IsProbabilityMeasure P := h.1.isProbabilityMeasure

theorem IsUniformEigenvalues.aemeasurable_coord {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam)
    (k : Fin d) : AEMeasurable (fun ω ↦ lam ω k) P := (h.2 k).aemeasurable

theorem IsUniformEigenvalues.aemeasurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam) :
    AEMeasurable lam P := aemeasurable_pi_iff.mpr h.aemeasurable_coord

/-- Sub-indexing `IsUniformEigenvalues` along an injective map `g : Fin m → Fin d`. -/
theorem IsUniformEigenvalues.precomp {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam)
    {g : Fin m → Fin d} (hg : Function.Injective g) :
    IsUniformEigenvalues P (fun ω i ↦ lam ω (g i)) := ⟨h.1.precomp hg, fun i ↦ h.2 (g i)⟩

/-- Permutation invariance of `IsUniformEigenvalues` under `σ : Equiv.Perm (Fin d)`. -/
theorem IsUniformEigenvalues.perm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam)
    (σ : Equiv.Perm (Fin d)) :
    IsUniformEigenvalues P (fun ω k ↦ lam ω (σ k)) := h.precomp σ.injective

private lemma volume_Icc_neg_one_one : MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Icc]; norm_num

private lemma isProbabilityMeasure_cond_Icc :
    MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1)) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [volume_Icc_neg_one_one]; norm_num
  · rw [volume_Icc_neg_one_one]; exact ENNReal.ofNat_ne_top

/-- The canonical product probability measure on `Fin d → ℝ` representing `d` independent uniform
random variables on `[-1, 1]`. -/
noncomputable def uniformCubeMeasure (d : ℕ) : MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin d ↦ ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1))

theorem uniformCubeMeasure_def (d : ℕ) : uniformCubeMeasure d = MeasureTheory.Measure.pi
    (fun _ : Fin d ↦ ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1)) := by rfl

/-- `uniformCubeMeasure d` is a probability measure for every `d : ℕ`. -/
instance instIsProbabilityMeasureUniformCubeMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformCubeMeasure d) := by
  have := isProbabilityMeasure_cond_Icc
  rw [uniformCubeMeasure_def]; infer_instance

/-- Joint non-vacuity on the canonical product space: the identity coordinate map `id` on
`Fin d → ℝ` satisfies `IsUniformEigenvalues` under `uniformCubeMeasure d`. -/
theorem isUniformEigenvalues_uniformCubeMeasure (d : ℕ) :
    IsUniformEigenvalues (uniformCubeMeasure d) id := by
  have := isProbabilityMeasure_cond_Icc
  rw [isUniformEigenvalues_iff, uniformCubeMeasure_def]; refine ⟨?_, fun k ↦ ?_⟩
  · simpa using ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin d ↦ (id : ℝ → ℝ))
      (μ := fun _ : Fin d ↦ ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1))
      (fun _ ↦ aemeasurable_id)
  · exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1)) k).hasLaw

/-- Under `IsUniformEigenvalues P lam`, the joint push-forward law of `lam` is
`uniformCubeMeasure d`. -/
theorem IsUniformEigenvalues.hasLaw_uniformCubeMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam) :
    ProbabilityTheory.HasLaw lam (uniformCubeMeasure d) P where
  aemeasurable := h.aemeasurable
  map_eq := by simpa only [uniformCubeMeasure_def, (h.2 _).map_eq] using
    h.1.map_fun_eq_pi_map h.aemeasurable_coord

/-- Explicit density representation of `uniformCubeMeasure d` as `(2⁻¹) ^ d` times Lebesgue measure
restricted to the hypercube `[-1, 1]^d`. -/
theorem uniformCubeMeasure_eq_smul_restrict (d : ℕ) :
    uniformCubeMeasure d =
      (((2 : ℝ≥0∞)⁻¹) ^ d) •
        (MeasureTheory.volume.restrict (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)) := by
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1)) :=
    isProbabilityMeasure_cond_Icc
  rw [uniformCubeMeasure_def]
  refine MeasureTheory.Measure.pi_eq fun s hs ↦ ?_
  simp only [smul_apply, MeasureTheory.Measure.restrict_apply (MeasurableSet.univ_pi hs),
    smul_eq_mul]
  have hinter : (Set.univ.pi s) ∩ (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) =
      Set.univ.pi (fun i : Fin d ↦ s i ∩ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hinter, MeasureTheory.volume_pi_pi]
  have hcond : ∀ i : Fin d,
      ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) (s i) =
        (2 : ℝ≥0∞)⁻¹ * MeasureTheory.volume (s i ∩ Set.Icc (-1 : ℝ) 1) := fun i ↦ by
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, volume_Icc_neg_one_one, Set.inter_comm]
  simp_rw [hcond, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The complement of `[-1, 1]^d` has `uniformCubeMeasure d`-measure zero. -/
theorem uniformCubeMeasure_compl_cube_eq_zero (d : ℕ) :
    uniformCubeMeasure d (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [uniformCubeMeasure_eq_smul_restrict, smul_apply,
    MeasureTheory.Measure.restrict_apply hQ.compl, Set.compl_inter_self,
    MeasureTheory.measure_empty, smul_zero]

/-- For any set `A : Set (Fin d → ℝ)` of finite Lebesgue measure, its `uniformCubeMeasure d`
probability is at most `volume.real A / 2 ^ d`. -/
theorem uniformCubeMeasure_real_le {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : MeasureTheory.volume A ≠ ⊤) :
    (uniformCubeMeasure d).real A ≤ MeasureTheory.volume.real A / (2 : ℝ) ^ d := by
  have hle_enn : uniformCubeMeasure d A ≤ ((2 : ℝ≥0∞)⁻¹ ^ d) * MeasureTheory.volume A := by
    rw [uniformCubeMeasure_eq_smul_restrict, smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (MeasureTheory.Measure.restrict_apply_le _ A) (by positivity)
  have hfin : ((2 : ℝ≥0∞)⁻¹ ^ d) * MeasureTheory.volume A ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) hA
  have hreal := ENNReal.toReal_mono hfin hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
  simpa [MeasureTheory.Measure.real, div_eq_inv_mul, inv_pow] using hreal

/-- Outer-measure complement bound for probability measures: if `Aᶜ ⊆ B`, then
`1 - P.real B ≤ P.real A` without requiring measurability of `A` or `B`. -/
theorem one_sub_measureReal_le_of_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {A B : Set Ω} (hAB : Aᶜ ⊆ B) :
    1 - P.real B ≤ P.real A := by
  have huniv : (Set.univ : Set Ω) ⊆ A ∪ B := fun ω _ ↦
    (Classical.em (ω ∈ A)).elim Or.inl fun hω ↦ Or.inr (hAB hω)
  have h1 : 1 ≤ P.real (A ∪ B) := by
    simpa using MeasureTheory.measureReal_mono huniv (MeasureTheory.measure_ne_top P (A ∪ B))
  linarith [MeasureTheory.measureReal_union_le (μ := P) A B]

/-- Unitary change of basis `toEigenbasis` lifted to `PureState d`. -/
noncomputable def toEigenbasisPureState {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) : PureState d :=
  ⟨toEigenbasis H hH ψ₀.1, isPureStateVec_toEigenbasis hH ψ₀.2⟩
theorem toEigenbasisPureState_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) : toEigenbasisPureState H hH ψ₀ =
      ⟨toEigenbasis H hH ψ₀.1, isPureStateVec_toEigenbasis hH ψ₀.2⟩ := by rfl
@[simp] theorem toEigenbasisPureState_coe {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) :
    (toEigenbasisPureState H hH ψ₀).1 = toEigenbasis H hH ψ₀.1 := by rfl

/-- Unitary change of basis `fromEigenbasis` lifted to `PureState d`. -/
noncomputable def fromEigenbasisPureState {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) : PureState d :=
  ⟨fromEigenbasis H hH ψ₀.1, isPureStateVec_fromEigenbasis hH ψ₀.2⟩
theorem fromEigenbasisPureState_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) : fromEigenbasisPureState H hH ψ₀ =
      ⟨fromEigenbasis H hH ψ₀.1, isPureStateVec_fromEigenbasis hH ψ₀.2⟩ := by rfl
@[simp] theorem fromEigenbasisPureState_coe {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) :
    (fromEigenbasisPureState H hH ψ₀).1 = fromEigenbasis H hH ψ₀.1 := by rfl
@[simp] theorem toEigenbasisPureState_fromEigenbasisPureState {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) :
    toEigenbasisPureState H hH (fromEigenbasisPureState H hH ψ₀) = ψ₀ :=
  Subtype.ext (toEigenbasis_fromEigenbasis H hH ψ₀.1)

/-- Unitary invariance of `exitTime` under `toEigenbasisPureState`. -/
theorem exitTime_evolvePureState_eq_eigenEvolvePureState {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) (ε : ℝ) :
    exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε =
      exitTime (fun t ↦ eigenEvolvePureState hH.eigenvalues t (toEigenbasisPureState H hH ψ₀))
        (toEigenbasisPureState H hH ψ₀) ε := by
  rw [exitTime_def, exitTime_def]; congr 1; ext t
  simp [mem_exitTimeSet, PureState.dist_eq, pureTraceDist_evolveVec_eq_eigenEvolveVec]

/-- Unitary invariance of `recTime` under `toEigenbasisPureState`. -/
theorem recTime_evolvePureState_eq_eigenEvolvePureState {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) (ε : ℝ) :
    recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε =
      recTime (fun t ↦ eigenEvolvePureState hH.eigenvalues t (toEigenbasisPureState H hH ψ₀))
        (toEigenbasisPureState H hH ψ₀) ε := by
  rw [recTime_def, recTime_def]; congr 1; ext t
  simp [mem_recTimeSet, exitTime_evolvePureState_eq_eigenEvolvePureState, PureState.dist_eq,
    pureTraceDist_evolveVec_eq_eigenEvolveVec]

end UniformEigenvalueModel

/-! ### 2. Initial States and Effective Dimension -/

section InitialStatesAndEffectiveDimension

/-- The uniform eigenbasis superposition vector `|ψ₀⟩ = ∑_{k=1}^d (1 / √d) |k⟩`
(, `PRL_supplement.tex:167-169`). -/
noncomputable def uniformSuperpositionVec (d : ℕ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ ((1 / Real.sqrt d : ℝ) : ℂ)
theorem uniformSuperpositionVec_def (d : ℕ) :
    uniformSuperpositionVec d = WithLp.toLp 2 fun _ : Fin d ↦ ((1 / Real.sqrt d : ℝ) : ℂ) := by rfl
@[simp] theorem uniformSuperpositionVec_apply (d : ℕ) (k : Fin d) :
    uniformSuperpositionVec d k = ((1 / Real.sqrt d : ℝ) : ℂ) := by rfl

theorem norm_uniformSuperpositionVec_apply_sq {d : ℕ} (hd : 1 ≤ d) (k : Fin d) :
    ‖uniformSuperpositionVec d k‖ ^ 2 = 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [uniformSuperpositionVec_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_pow, one_pow, Real.sq_sqrt hd_pos.le]

/-- For `1 ≤ d`, `uniformSuperpositionVec d` is a unit pure quantum state vector. -/
theorem isPureStateVec_uniformSuperpositionVec {d : ℕ} (hd : 1 ≤ d) :
    IsPureStateVec (uniformSuperpositionVec d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [isPureStateVec_iff_sum_norm_sq]; simp_rw [norm_uniformSuperpositionVec_apply_sq hd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hd_pos.ne']

/-- The uniform superposition state in `PureState d` for `1 ≤ d`. -/
noncomputable def uniformSuperpositionPureState {d : ℕ} (hd : 1 ≤ d) : PureState d :=
  ⟨uniformSuperpositionVec d, isPureStateVec_uniformSuperpositionVec hd⟩
theorem uniformSuperpositionPureState_def {d : ℕ} (hd : 1 ≤ d) : uniformSuperpositionPureState hd =
    ⟨uniformSuperpositionVec d, isPureStateVec_uniformSuperpositionVec hd⟩ := by rfl
@[simp] theorem uniformSuperpositionPureState_coe {d : ℕ} (hd : 1 ≤ d) :
    (uniformSuperpositionPureState hd).1 = uniformSuperpositionVec d := by rfl

/-- Effective dimension (inverse participation ratio) `d_eff = (∑_k ‖ψ k‖ ^ 4)⁻¹`
(`PRL_supplement.tex:420-422`). -/
noncomputable def effectiveDimension {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) : ℝ :=
  (∑ k : Fin d, ‖ψ k‖ ^ 4)⁻¹
theorem effectiveDimension_def {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    effectiveDimension ψ = (∑ k : Fin d, ‖ψ k‖ ^ 4)⁻¹ := by rfl
@[simp] theorem effectiveDimension_nonneg {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    0 ≤ effectiveDimension ψ := inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ by positivity)

theorem sum_norm_pow_four_pos_of_isPureStateVec {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) : 0 < ∑ k : Fin d, ‖ψ k‖ ^ 4 := by
  have hsum2 : ∑ k : Fin d, ‖ψ k‖ ^ 2 = 1 := isPureStateVec_iff_sum_norm_sq.mp hψ
  have hex : ∃ k : Fin d, 0 < ‖ψ k‖ ^ 2 := by
    by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun k _ ↦ hall k]
  rcases hex with ⟨k₀, hk₀⟩
  have hk₀4 : 0 < ‖ψ k₀‖ ^ 4 := by
    rw [show ‖ψ k₀‖ ^ 4 = (‖ψ k₀‖ ^ 2) ^ 2 by ring]; exact sq_pos_of_pos hk₀
  exact hk₀4.trans_le (Finset.single_le_sum (f := fun k : Fin d ↦ ‖ψ k‖ ^ 4)
    (fun k _ ↦ pow_nonneg (norm_nonneg (ψ k)) 4) (Finset.mem_univ k₀))

theorem effectiveDimension_pos {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    0 < effectiveDimension ψ := inv_pos.mpr (sum_norm_pow_four_pos_of_isPureStateVec hψ)

/-- For any pure state vector `ψ`, `1 ≤ effectiveDimension ψ`. -/
theorem one_le_effectiveDimension {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) : 1 ≤ effectiveDimension ψ := by
  have hpos := sum_norm_pow_four_pos_of_isPureStateVec hψ
  have hsum2 : ∑ k : Fin d, ‖ψ k‖ ^ 2 = 1 := isPureStateVec_iff_sum_norm_sq.mp hψ
  have hle1 : ∑ k : Fin d, ‖ψ k‖ ^ 4 ≤ 1 := by
    rw [← hsum2]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : ‖ψ k‖ ^ 2 ≤ 1 := by
      rw [← hsum2]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖ψ j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    nlinarith [sq_nonneg (‖ψ k‖ ^ 2)]
  rw [effectiveDimension_def]; exact (one_le_inv₀ hpos).mpr hle1

/-- The uniform superposition state in dimension `d ≥ 1` has effective dimension `d`. -/
@[simp] theorem effectiveDimension_uniformSuperpositionVec {d : ℕ} (hd : 1 ≤ d) :
    effectiveDimension (uniformSuperpositionVec d) = (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [effectiveDimension_def]
  have hterm : ∀ k : Fin d, ‖uniformSuperpositionVec d k‖ ^ 4 = 1 / (d : ℝ) ^ 2 := fun k ↦ by
    rw [show ‖uniformSuperpositionVec d k‖ ^ 4 = (‖uniformSuperpositionVec d k‖ ^ 2) ^ 2 by ring,
      norm_uniformSuperpositionVec_apply_sq hd, div_pow, one_pow]
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']

/-- Initial state vector with small effective dimension (,
`PRL_supplement.tex:426-429`). -/
noncomputable def smallEffDimStateVec (d : ℕ) (η : ℝ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ if k.1 = 0 then ((Real.sqrt η : ℝ) : ℂ)
    else ((Real.sqrt ((1 - η) / ((d : ℝ) - 1)) : ℝ) : ℂ)

theorem smallEffDimStateVec_def (d : ℕ) (η : ℝ) : smallEffDimStateVec d η =
    WithLp.toLp 2 fun k : Fin d ↦ if k.1 = 0 then ((Real.sqrt η : ℝ) : ℂ)
      else ((Real.sqrt ((1 - η) / ((d : ℝ) - 1)) : ℝ) : ℂ) := by rfl
@[simp] theorem smallEffDimStateVec_apply (d : ℕ) (η : ℝ) (k : Fin d) :
    smallEffDimStateVec d η k = if k.1 = 0 then ((Real.sqrt η : ℝ) : ℂ)
      else ((Real.sqrt ((1 - η) / ((d : ℝ) - 1)) : ℝ) : ℂ) := by rfl

/-- Permuted low-effective-dimension state vector (`PRL_supplement.tex:429`). -/
noncomputable def permutedSmallEffDimStateVec (d : ℕ) (η : ℝ) (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun k : Fin d ↦ smallEffDimStateVec d η (σ k)
theorem permutedSmallEffDimStateVec_def (d : ℕ) (η : ℝ) (σ : Equiv.Perm (Fin d)) :
    permutedSmallEffDimStateVec d η σ =
      WithLp.toLp 2 fun k : Fin d ↦ smallEffDimStateVec d η (σ k) := by rfl
@[simp] theorem permutedSmallEffDimStateVec_apply (d : ℕ) (η : ℝ) (σ : Equiv.Perm (Fin d))
    (k : Fin d) : permutedSmallEffDimStateVec d η σ k = smallEffDimStateVec d η (σ k) := by rfl
@[simp] theorem permutedSmallEffDimStateVec_refl (d : ℕ) (η : ℝ) :
    permutedSmallEffDimStateVec d η (Equiv.refl (Fin d)) = smallEffDimStateVec d η := by ext k; simp

theorem norm_smallEffDimStateVec_apply_sq {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (k : Fin d) :
    ‖smallEffDimStateVec d η k‖ ^ 2 = if k.1 = 0 then η else (1 - η) / ((d : ℝ) - 1) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd]
  have hdiv_nn : 0 ≤ (1 - η) / ((d : ℝ) - 1) := div_nonneg (sub_nonneg.mpr hη1) hd1_pos.le
  rw [smallEffDimStateVec_apply]; split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hη0]
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hdiv_nn]

/-- For `2 ≤ d` and `0 ≤ η ≤ 1`, `smallEffDimStateVec d η` is a unit pure quantum state vector. -/
theorem isPureStateVec_smallEffDimStateVec {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) : IsPureStateVec (smallEffDimStateVec d η) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcast : ((n.succ : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  rw [isPureStateVec_iff_sum_norm_sq]; simp_rw [norm_smallEffDimStateVec_apply_sq hd hη0 hη1, hcast]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hn_pos.ne']; ring

/-- For `2 ≤ d` and `0 ≤ η ≤ 1`, `permutedSmallEffDimStateVec d η σ` is a unit pure state vector. -/
theorem isPureStateVec_permutedSmallEffDimStateVec {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (σ : Equiv.Perm (Fin d)) :
    IsPureStateVec (permutedSmallEffDimStateVec d η σ) := by
  rw [isPureStateVec_iff_sum_norm_sq]; simp_rw [permutedSmallEffDimStateVec_apply]
  rw [Equiv.sum_comp σ fun k ↦ ‖smallEffDimStateVec d η k‖ ^ 2]
  exact isPureStateVec_iff_sum_norm_sq.mp (isPureStateVec_smallEffDimStateVec hd hη0 hη1)

/-- The state `smallEffDimStateVec d η` packaged in `PureState d`. -/
noncomputable def smallEffDimPureState {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) : PureState d :=
  ⟨smallEffDimStateVec d η, isPureStateVec_smallEffDimStateVec hd hη0 hη1⟩
theorem smallEffDimPureState_def {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    smallEffDimPureState hd hη0 hη1 =
      ⟨smallEffDimStateVec d η, isPureStateVec_smallEffDimStateVec hd hη0 hη1⟩ := by rfl
@[simp] theorem smallEffDimPureState_coe {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (smallEffDimPureState hd hη0 hη1).1 = smallEffDimStateVec d η := by rfl

/-- The permuted state `permutedSmallEffDimStateVec d η σ` packaged in `PureState d`. -/
noncomputable def permutedSmallEffDimPureState {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (σ : Equiv.Perm (Fin d)) : PureState d :=
  ⟨permutedSmallEffDimStateVec d η σ, isPureStateVec_permutedSmallEffDimStateVec hd hη0 hη1 σ⟩
theorem permutedSmallEffDimPureState_def {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (σ : Equiv.Perm (Fin d)) : permutedSmallEffDimPureState hd hη0 hη1 σ =
      ⟨permutedSmallEffDimStateVec d η σ,
        isPureStateVec_permutedSmallEffDimStateVec hd hη0 hη1 σ⟩ := by rfl
@[simp] theorem permutedSmallEffDimPureState_coe {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (σ : Equiv.Perm (Fin d)) :
    (permutedSmallEffDimPureState hd hη0 hη1 σ).1 = permutedSmallEffDimStateVec d η σ := by rfl

/-- Effective dimension is invariant under permuting coordinates of `smallEffDimStateVec`. -/
@[simp] theorem effectiveDimension_permutedSmallEffDimStateVec (d : ℕ) (η : ℝ)
    (σ : Equiv.Perm (Fin d)) : effectiveDimension (permutedSmallEffDimStateVec d η σ) =
      effectiveDimension (smallEffDimStateVec d η) := by
  rw [effectiveDimension_def, effectiveDimension_def]; congr 1
  simp_rw [permutedSmallEffDimStateVec_apply]
  exact Equiv.sum_comp σ fun k ↦ ‖smallEffDimStateVec d η k‖ ^ 4

/-- First identity in  (`PRL_supplement.tex:435`):
`effectiveDimension (smallEffDimStateVec d η) = (η ^ 2 + (1 - η) ^ 2 / (d - 1))⁻¹`. -/
theorem effectiveDimension_smallEffDimStateVec_eq_inv {d : ℕ} (hd : 2 ≤ d) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    effectiveDimension (smallEffDimStateVec d η) =
      (η ^ 2 + (1 - η) ^ 2 / ((d : ℝ) - 1))⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcast : ((n.succ : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  rw [effectiveDimension_def]; congr 1
  have hterm : ∀ k : Fin n.succ, ‖smallEffDimStateVec n.succ η k‖ ^ 4 =
      (if k.1 = 0 then η else (1 - η) / (n : ℝ)) ^ 2 := fun k ↦ by
    rw [show ‖smallEffDimStateVec n.succ η k‖ ^ 4 =
        (‖smallEffDimStateVec n.succ η k‖ ^ 2) ^ 2 by ring,
      norm_smallEffDimStateVec_apply_sq hd hη0 hη1, hcast]
  simp_rw [hterm, hcast]; rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- Exact rational formula in  (`PRL_supplement.tex:435-436`):
`effectiveDimension (smallEffDimStateVec d η) = (d - 1) / (d * η ^ 2 + 1 - 2 * η)`. -/
theorem effectiveDimension_smallEffDimStateVec {d : ℕ} (hd : 2 ≤ d) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    effectiveDimension (smallEffDimStateVec d η) =
      ((d : ℝ) - 1) / ((d : ℝ) * η ^ 2 + 1 - 2 * η) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd]
  have hden_pos : 0 < (d : ℝ) * η ^ 2 + 1 - 2 * η := by
    rw [show (d : ℝ) * η ^ 2 + 1 - 2 * η = ((d : ℝ) - 1) * η ^ 2 + (1 - η) ^ 2 by ring]
    by_cases hη_eq : η = 1
    · subst hη_eq; linarith
    · nlinarith [sq_nonneg η, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hη_eq))]
  rw [effectiveDimension_smallEffDimStateVec_eq_inv hd hη0 hη1]
  field_simp [hd1_pos.ne', hden_pos.ne']; ring

/-- Upper bound in  (`PRL_supplement.tex:436`): when `2 ≤ d`,
`2 / d < η`, and `η ≤ 1`,
`effectiveDimension (smallEffDimStateVec d η) < 1 / (η ^ 2 - 2 * η / d)`. -/
theorem effectiveDimension_smallEffDimStateVec_lt {d : ℕ} (hd : 2 ≤ d) {η : ℝ}
    (hη_low : 2 / (d : ℝ) < η) (hη1 : η ≤ 1) :
    effectiveDimension (smallEffDimStateVec d η) < 1 / (η ^ 2 - 2 * η / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := lt_trans (by positivity) hη_low
  have hdη : 2 < η * (d : ℝ) := (div_lt_iff₀ hd_pos).mp hη_low
  have hsub_pos : 0 < η ^ 2 - 2 * η / (d : ℝ) := by
    have hmul_pos : 0 < η * ((d : ℝ) * η - 2) := mul_pos hη_pos (by linarith)
    rw [show η ^ 2 - 2 * η / (d : ℝ) = (η * ((d : ℝ) * η - 2)) / (d : ℝ) by
      field_simp [hd_pos.ne']]; positivity
  have hden_pos : 0 < (d : ℝ) * η ^ 2 + 1 - 2 * η := by nlinarith
  rw [effectiveDimension_smallEffDimStateVec hd hη_pos.le hη1, div_lt_div_iff₀ hden_pos hsub_pos]
  have hexpand : ((d : ℝ) - 1) * (η ^ 2 - 2 * η / (d : ℝ)) =
      ((d : ℝ) * η ^ 2 - 2 * η) - (η ^ 2 - 2 * η / (d : ℝ)) := by field_simp [hd_pos.ne']
  linarith

end InitialStatesAndEffectiveDimension

/-! ### 3. Hoeffding's Inequality -/

section Hoeffding

/-- Sharp Hoeffding inequality (with the optimal factor `2` in the exponent) for finite sums of
mutually independent almost-surely bounded random variables, derived from
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`. -/
theorem hoeffding_ineq_sharp_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ} {a b : ι → ℝ} (s : Finset ι)
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_meas : ∀ k ∈ s, AEMeasurable (X k) P)
    (h_bdd : ∀ k ∈ s, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (a k) (b k))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ ∑ k ∈ s, X k ω - ∑ k ∈ s, ∫ ω', X k ω' ∂P} ≤
      Real.exp (-2 * δ ^ 2 / ∑ k ∈ s, (b k - a k) ^ 2) := by
  have : MeasureTheory.IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun k ω ↦ X k ω - ∫ ω', X k ω' ∂P
  have hY_indep : ProbabilityTheory.iIndepFun Y P :=
    h_indep.comp (fun k x ↦ x - ∫ ω', X k ω' ∂P) (fun _ ↦ measurable_id.sub_const _)
  let c : ι → ℝ≥0 := fun k ↦ (‖b k - a k‖₊ / 2) ^ 2
  have hY_subG : ∀ k ∈ s, ProbabilityTheory.HasSubgaussianMGF (Y k) (c k) P :=
    fun k hk ↦ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (h_meas k hk) (h_bdd k hk)
  have htail :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG hδ
  have hset : {ω | δ ≤ ∑ k ∈ s, X k ω - ∑ k ∈ s, ∫ ω', X k ω' ∂P} =
      {ω | δ ≤ ∑ k ∈ s, Y k ω} := by ext ω; simp [Y, Finset.sum_sub_distrib]
  have hsum_c : (2 : ℝ) * ↑(∑ k ∈ s, c k) = (∑ k ∈ s, (b k - a k) ^ 2) / 2 := by
    push_cast; rw [Finset.sum_div]; simp only [Finset.mul_sum, c]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
    rw [div_pow, sq_abs]; ring
  rw [hset]; refine htail.trans_eq ?_; rw [hsum_c]; congr 1
  by_cases hS : ∑ k ∈ s, (b k - a k) ^ 2 = 0
  · simp [hS]
  · field_simp [hS]

/-- Sharp Hoeffding inequality indexed over a `Fintype` `ι`. -/
theorem hoeffding_ineq_sharp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_meas : ∀ k : ι, AEMeasurable (X k) P)
    (h_bdd : ∀ k : ι, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (a k) (b k))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ ∑ k : ι, X k ω - ∑ k : ι, ∫ ω', X k ω' ∂P} ≤
      Real.exp (-2 * δ ^ 2 / ∑ k : ι, (b k - a k) ^ 2) :=
  hoeffding_ineq_sharp_finset Finset.univ h_indep (fun k _ ↦ h_meas k) (fun k _ ↦ h_bdd k) hδ

/-- Hoeffding's inequality (, `PRL_supplement.tex:207-212`, display
`209-211`): for mutually independent random variables `X k` satisfying `a k ≤ X k ≤ b k` almost
surely and `0 < δ`,
`P.real {ω | δ ≤ ∑ k, X k ω - ∑ k, ∫ X k} ≤ exp (-δ ^ 2 / ∑ k, (b k - a k) ^ 2)`. -/
theorem hoeffding_ineq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_meas : ∀ k : ι, AEMeasurable (X k) P)
    (h_bdd : ∀ k : ι, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (a k) (b k))
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ ∑ k : ι, X k ω - ∑ k : ι, ∫ ω', X k ω' ∂P} ≤
      Real.exp (-δ ^ 2 / ∑ k : ι, (b k - a k) ^ 2) := by
  refine (hoeffding_ineq_sharp h_indep h_meas h_bdd hδ.le).trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Hoeffding

/-! ### 4. Moments of Uniform `[-1, 1]` and Propositions S6 & S2 -/

section MomentConcentrationAndExitTime

/-- Almost-sure `[-1, 1]` bound for a `pdf.IsUniform` random variable on `[-1, 1]`. -/
theorem ae_mem_Icc_of_isUniform_neg_one_one {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume) :
    ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [MeasureTheory.ae_iff]
  change P (Y ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) = 0
  rw [hu.measure_preimage measurableSet_Icc.compl, Set.inter_compl_self,
    MeasureTheory.measure_empty, ENNReal.zero_div]

/-- General power-moment formula for a random variable `Y` uniformly distributed on `[-1, 1]`:
`∫ ω, (Y ω) ^ m ∂P = (1 - (-1) ^ (m + 1)) / (2 * (m + 1))`. -/
theorem integral_pow_of_isUniform_neg_one_one {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume) (m : ℕ) :
    ∫ ω, (Y ω) ^ m ∂P = (1 - (-1 : ℝ) ^ (m + 1)) / (2 * ((m : ℝ) + 1)) := by
  have hmap : ∫ ω, (Y ω) ^ m ∂P = ∫ x, x ^ m ∂(P.map Y) :=
    (MeasureTheory.integral_map hu.aemeasurable
      (continuous_pow m).aestronglyMeasurable).symm
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hmap, hu.map_eq, ProbabilityTheory.cond, MeasureTheory.integral_smul_measure,
    volume_Icc_neg_one_one, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_pow]
  field_simp [hm1_ne]

private lemma integral_of_isUniform_neg_one_one {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume) :
    ∫ ω, Y ω ∂P = 0 := by simpa using integral_pow_of_isUniform_neg_one_one hu 1

private lemma integral_sq_of_isUniform_neg_one_one {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume) :
    ∫ ω, (Y ω) ^ 2 ∂P = 1 / 3 := by
  have h := integral_pow_of_isUniform_neg_one_one hu 2; norm_num at h; exact h

private lemma integral_pow_four_of_isUniform_neg_one_one {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (-1 : ℝ) 1) P MeasureTheory.volume) :
    ∫ ω, (Y ω) ^ 4 ∂P = 1 / 5 := by
  have h := integral_pow_of_isUniform_neg_one_one hu 4; norm_num at h; exact h

/-- For a diagonal Hamiltonian `diagonalHamiltonian μ`, shifting by `⟨H⟩ I` shifts each diagonal
entry by `expectation ψ₀ (diagonalHamiltonian μ)`. -/
@[simp] theorem shiftedHamiltonian_diagonalHamiltonian {d : ℕ} (ψ₀ : EuclideanSpace ℂ (Fin d))
    (μ : Fin d → ℝ) : shiftedHamiltonian ψ₀ (diagonalHamiltonian μ) =
      diagonalHamiltonian (fun k ↦ μ k - expectation ψ₀ (diagonalHamiltonian μ)) := by
  ext i j; rw [shiftedHamiltonian_def, diagonalHamiltonian_def, diagonalHamiltonian_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Standard variance identity `⟨ΔH²⟩ = ⟨H²⟩ - ⟨H⟩²` for a diagonal Hamiltonian on a pure state. -/
theorem hamiltonianVariance_diagonalHamiltonian_eq {d : ℕ} {ψ₀ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ₀) (μ : Fin d → ℝ) :
    hamiltonianVariance ψ₀ (diagonalHamiltonian μ) =
      expectation ψ₀ (diagonalHamiltonian μ ^ 2) - expectation ψ₀ (diagonalHamiltonian μ) ^ 2 := by
  let c := expectation ψ₀ (diagonalHamiltonian μ)
  have hsum1 : ∑ k : Fin d, ‖ψ₀ k‖ ^ 2 = 1 := isPureStateVec_iff_sum_norm_sq.mp hψ
  have hc_sum : ∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * μ k = c := by
    simpa [c] using (expectation_diagonalHamiltonian_pow μ ψ₀ 1).symm
  rw [hamiltonianVariance_def, shiftedHamiltonian_diagonalHamiltonian,
    expectation_diagonalHamiltonian_pow, expectation_diagonalHamiltonian_pow]
  change (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (μ k - c) ^ 2) = (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * μ k ^ 2) - c ^ 2
  have hexpand : (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (μ k - c) ^ 2) =
      (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * μ k ^ 2) - 2 * c * (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * μ k) +
        c ^ 2 * (∑ k : Fin d, ‖ψ₀ k‖ ^ 2) := by
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, hc_sum, hsum1]; ring

/-- Fourth central moment formula `⟨ΔH⁴⟩ = ∑_k ‖ψ₀ k‖² (μ k - ⟨H⟩)⁴` for a diagonal Hamiltonian. -/
theorem hamiltonianFourthMoment_diagonalHamiltonian_eq {d : ℕ} (ψ₀ : EuclideanSpace ℂ (Fin d))
    (μ : Fin d → ℝ) : hamiltonianFourthMoment ψ₀ (diagonalHamiltonian μ) =
      ∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (μ k - expectation ψ₀ (diagonalHamiltonian μ)) ^ 4 := by
  rw [hamiltonianFourthMoment_def, shiftedHamiltonian_diagonalHamiltonian,
    expectation_diagonalHamiltonian_pow]

/-- The high-probability good moment event for `lam : Ω → Fin d → ℝ` and initial state `ψ₀`, on
which `|⟨H⟩| < 1 / 10`, `7 / 30 < ⟨H²⟩ < 1 / 2`, and `∀ k, |λ_k| ≤ 1`. -/
def goodMomentEvent {d : ℕ} {Ω : Type*} (lam : Ω → Fin d → ℝ) (ψ₀ : PureState d) : Set Ω :=
  { ω : Ω | |expectation ψ₀.1 (diagonalHamiltonian (lam ω))| < 1 / 10 ∧
    7 / 30 < expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) ∧
    expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) < 1 / 2 ∧ ∀ k : Fin d, |lam ω k| ≤ 1 }

theorem goodMomentEvent_def {d : ℕ} {Ω : Type*} (lam : Ω → Fin d → ℝ) (ψ₀ : PureState d) :
    goodMomentEvent lam ψ₀ = { ω : Ω | |expectation ψ₀.1 (diagonalHamiltonian (lam ω))| < 1 / 10 ∧
      7 / 30 < expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) ∧
      expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) < 1 / 2 ∧
      ∀ k : Fin d, |lam ω k| ≤ 1 } := by rfl

@[simp] theorem mem_goodMomentEvent {d : ℕ} {Ω : Type*} {lam : Ω → Fin d → ℝ}
    {ψ₀ : PureState d} {ω : Ω} : ω ∈ goodMomentEvent lam ψ₀ ↔
      |expectation ψ₀.1 (diagonalHamiltonian (lam ω))| < 1 / 10 ∧
      7 / 30 < expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) ∧
      expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) < 1 / 2 ∧
      ∀ k : Fin d, |lam ω k| ≤ 1 := by rfl

private lemma hoeffding_weighted_comp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (w : Fin d → ℝ) (hw : ∀ k : Fin d, 0 ≤ w k)
    {f : ℝ → ℝ} (hf : Measurable f) {lo hi : ℝ}
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ∈ Set.Icc lo hi) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ ∑ k : Fin d, w k * f (lam ω k) -
        ∑ k : Fin d, w k * ∫ ω', f (lam ω' k) ∂P} ≤
      Real.exp (-2 * δ ^ 2 / ((hi - lo) ^ 2 * ∑ k : Fin d, w k ^ 2)) := by
  have h_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ w k * f (lam ω k)) P :=
    h.1.comp (fun k x ↦ w k * f x) (fun k ↦ measurable_const.mul hf)
  have h_meas : ∀ k : Fin d, AEMeasurable (fun ω ↦ w k * f (lam ω k)) P :=
    fun k ↦ (hf.comp_aemeasurable (h.aemeasurable_coord k)).const_mul (w k)
  have h_ae : ∀ k : Fin d, ∀ᵐ ω ∂P, w k * f (lam ω k) ∈ Set.Icc (w k * lo) (w k * hi) := fun k ↦ by
    filter_upwards [ae_mem_Icc_of_isUniform_neg_one_one (h.2 k)] with ω hω
    exact ⟨mul_le_mul_of_nonneg_left (hbdd _ hω).1 (hw k),
      mul_le_mul_of_nonneg_left (hbdd _ hω).2 (hw k)⟩
  have hb := hoeffding_ineq_sharp h_indep h_meas h_ae hδ
  have hint : ∀ k : Fin d, ∫ ω', w k * f (lam ω' k) ∂P = w k * ∫ ω', f (lam ω' k) ∂P :=
    fun k ↦ MeasureTheory.integral_const_mul (w k) _
  simp_rw [hint] at hb
  have hba : ∑ k : Fin d, (w k * hi - w k * lo) ^ 2 = (hi - lo) ^ 2 * ∑ k : Fin d, w k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hba] at hb

/-- Sharp upper bound `≤ 4 * exp (-effectiveDimension ψ₀.1 / 200)` on the failure probability of
`goodMomentEvent lam ψ₀` under `IsUniformEigenvalues P lam`. -/
theorem measureReal_compl_goodMomentEvent_le_sharp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (ψ₀ : PureState d) :
    P.real (goodMomentEvent lam ψ₀)ᶜ ≤ 4 * Real.exp (-effectiveDimension ψ₀.1 / 200) := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  let w : Fin d → ℝ := fun k ↦ ‖ψ₀.1 k‖ ^ 2
  have hw_nn : ∀ k : Fin d, 0 ≤ w k := fun _ ↦ sq_nonneg _
  have hw_sum : ∑ k : Fin d, w k = 1 := isPureStateVec_iff_sum_norm_sq.mp ψ₀.2
  let S : ℝ := ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 4
  have hS_pos : 0 < S := sum_norm_pow_four_pos_of_isPureStateVec ψ₀.2
  have hS_nn : 0 ≤ S⁻¹ := inv_nonneg.mpr hS_pos.le
  have hS_eq : ∑ k : Fin d, w k ^ 2 = S := Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring
  let E₀ : Set Ω := {ω | ¬ ∀ k : Fin d, |lam ω k| ≤ 1}
  have hE₀_zero : P.real E₀ = 0 := by
    have hae_all : ∀ᵐ ω ∂P, ∀ k : Fin d, |lam ω k| ≤ 1 := by
      rw [MeasureTheory.ae_all_iff]; intro k
      filter_upwards [ae_mem_Icc_of_isUniform_neg_one_one (h.2 k)] with ω hω using abs_le.mpr hω
    have hP0 : P E₀ = 0 := by rwa [MeasureTheory.ae_iff] at hae_all
    simp [MeasureTheory.Measure.real, hP0]
  let E₁ : Set Ω := {ω | (1 / 10 : ℝ) ≤ ∑ k : Fin d, w k * lam ω k -
    ∑ k : Fin d, w k * ∫ ω', lam ω' k ∂P}
  let E₂ : Set Ω := {ω | (1 / 10 : ℝ) ≤ ∑ k : Fin d, w k * (-lam ω k) -
    ∑ k : Fin d, w k * ∫ ω', -lam ω' k ∂P}
  let E₃ : Set Ω := {ω | (1 / 6 : ℝ) ≤ ∑ k : Fin d, w k * (lam ω k) ^ 2 -
    ∑ k : Fin d, w k * ∫ ω', (lam ω' k) ^ 2 ∂P}
  let E₄ : Set Ω := {ω | (1 / 10 : ℝ) ≤ ∑ k : Fin d, w k * (-(lam ω k) ^ 2) -
    ∑ k : Fin d, w k * ∫ ω', -(lam ω' k) ^ 2 ∂P}
  have hE₁ : P.real E₁ ≤ Real.exp (-effectiveDimension ψ₀.1 / 200) := by
    refine (hoeffding_weighted_comp h w hw_nn (f := fun x ↦ x) measurable_id (lo := -1) (hi := 1)
      (fun _ hx ↦ hx) (by norm_num)).trans_eq ?_
    rw [hS_eq, effectiveDimension_def]; congr 1
    change -2 * (1 / 10 : ℝ) ^ 2 / ((1 - -1) ^ 2 * S) = -S⁻¹ / 200; field_simp [hS_pos.ne']; ring
  have hE₂ : P.real E₂ ≤ Real.exp (-effectiveDimension ψ₀.1 / 200) := by
    refine (hoeffding_weighted_comp h w hw_nn (f := fun x ↦ -x) measurable_id.neg
      (lo := -1) (hi := 1) (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (by norm_num)).trans_eq ?_
    rw [hS_eq, effectiveDimension_def]; congr 1
    change -2 * (1 / 10 : ℝ) ^ 2 / ((1 - -1) ^ 2 * S) = -S⁻¹ / 200; field_simp [hS_pos.ne']; ring
  have hE₃ : P.real E₃ ≤ Real.exp (-effectiveDimension ψ₀.1 / 200) := by
    refine (hoeffding_weighted_comp h w hw_nn (f := fun x ↦ x ^ 2) (measurable_id.pow_const 2)
      (lo := 0) (hi := 1) (fun x hx ↦ ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩)
      (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
    rw [hS_eq, effectiveDimension_def]
    have heq : -2 * (1 / 6 : ℝ) ^ 2 / ((1 - 0) ^ 2 * S) = -S⁻¹ / 18 := by
      field_simp [hS_pos.ne']; ring
    rw [heq]; change -S⁻¹ / 18 ≤ -S⁻¹ / 200; linarith
  have hE₄ : P.real E₄ ≤ Real.exp (-effectiveDimension ψ₀.1 / 200) := by
    refine (hoeffding_weighted_comp h w hw_nn (f := fun x ↦ -(x ^ 2))
      (measurable_id.pow_const 2).neg (lo := -1) (hi := 0)
      (fun x hx ↦ ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg x]⟩) (by norm_num)).trans
      (Real.exp_le_exp.mpr ?_)
    rw [hS_eq, effectiveDimension_def, show -2 * (1 / 10 : ℝ) ^ 2 / ((0 - -1) ^ 2 * S) =
      -S⁻¹ / 50 by field_simp [hS_pos.ne']; ring]
    change -S⁻¹ / 50 ≤ -S⁻¹ / 200; linarith
  have hm₁ : ∑ k : Fin d, w k * ∫ ω', lam ω' k ∂P = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [integral_of_isUniform_neg_one_one (h.2 k), mul_zero]
  have hm₂ : ∑ k : Fin d, w k * ∫ ω', -lam ω' k ∂P = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [MeasureTheory.integral_neg, integral_of_isUniform_neg_one_one (h.2 k), neg_zero, mul_zero]
  have hm₃ : ∑ k : Fin d, w k * ∫ ω', (lam ω' k) ^ 2 ∂P = 1 / 3 := by
    simp_rw [fun k ↦ integral_sq_of_isUniform_neg_one_one (h.2 k), ← Finset.sum_mul, hw_sum,
      one_mul]
  have hm₄ : ∑ k : Fin d, w k * ∫ ω', -(lam ω' k) ^ 2 ∂P = -(1 / 3 : ℝ) := by
    have hk : ∀ k : Fin d, ∫ ω', -(lam ω' k) ^ 2 ∂P = -(1 / 3 : ℝ) := fun k ↦ by
      rw [MeasureTheory.integral_neg, integral_sq_of_isUniform_neg_one_one (h.2 k)]
    simp_rw [hk, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  have hsub : (goodMomentEvent lam ψ₀)ᶜ ⊆ E₀ ∪ (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) := by
    intro ω hω; rw [Set.mem_compl_iff, mem_goodMomentEvent] at hω
    by_cases h0 : ∀ k : Fin d, |lam ω k| ≤ 1
    · right
      have hexp1 : expectation ψ₀.1 (diagonalHamiltonian (lam ω)) = ∑ k, w k * lam ω k := by
        simpa [w] using expectation_diagonalHamiltonian_pow (lam ω) ψ₀.1 1
      have hexp2 : expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) =
          ∑ k, w k * (lam ω k) ^ 2 := by
        simpa [w] using expectation_diagonalHamiltonian_pow (lam ω) ψ₀.1 2
      by_cases ha : |expectation ψ₀.1 (diagonalHamiltonian (lam ω))| < 1 / 10
      · by_cases hb : 7 / 30 < expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2)
        · have hc : 1 / 2 ≤ expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) := by
            by_contra! hlt; exact hω ⟨ha, hb, hlt, h0⟩
          refine Or.inr (Or.inr (Or.inl ?_))
          change (1 / 6 : ℝ) ≤ ∑ k, w k * (lam ω k) ^ 2 - ∑ k, w k * ∫ ω', (lam ω' k) ^ 2 ∂P
          rw [hm₃, ← hexp2]; linarith
        · refine Or.inr (Or.inr (Or.inr ?_))
          change (1 / 10 : ℝ) ≤ ∑ k, w k * -(lam ω k) ^ 2 - ∑ k, w k * ∫ ω', -(lam ω' k) ^ 2 ∂P
          have hs4 : ∑ k, w k * -(lam ω k) ^ 2 =
              -expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) := by
            rw [hexp2]; simp [mul_neg, Finset.sum_neg_distrib]
          rw [hm₄, hs4]; linarith
      · rw [not_lt, le_abs] at ha; rcases ha with ha_pos | ha_neg
        · left
          change (1 / 10 : ℝ) ≤ ∑ k, w k * lam ω k - ∑ k, w k * ∫ ω', lam ω' k ∂P
          rw [hm₁, sub_zero, ← hexp1]; exact ha_pos
        · right; left
          change (1 / 10 : ℝ) ≤ ∑ k, w k * -lam ω k - ∑ k, w k * ∫ ω', -lam ω' k ∂P
          have hs2 : ∑ k, w k * -lam ω k = -expectation ψ₀.1 (diagonalHamiltonian (lam ω)) := by
            rw [hexp1]; simp [mul_neg, Finset.sum_neg_distrib]
          rw [hm₂, sub_zero, hs2]; linarith
    · exact Or.inl h0
  have h1 := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top P _)
  have h2 := MeasureTheory.measureReal_union_le (μ := P) E₀ (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)))
  have h3 := MeasureTheory.measureReal_union_le (μ := P) E₁ (E₂ ∪ (E₃ ∪ E₄))
  have h4 := MeasureTheory.measureReal_union_le (μ := P) E₂ (E₃ ∪ E₄)
  have h5 := MeasureTheory.measureReal_union_le (μ := P) E₃ E₄
  linarith

/-- Failure-probability bound `P.real (goodMomentEvent lam ψ₀)ᶜ ≤ 5 * exp (-d_eff / 400)`. -/
theorem measureReal_compl_goodMomentEvent_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (ψ₀ : PureState d) :
    P.real (goodMomentEvent lam ψ₀)ᶜ ≤ 5 * Real.exp (-effectiveDimension ψ₀.1 / 400) := by
  have hsharp := measureReal_compl_goodMomentEvent_le_sharp h ψ₀
  have hdeff_nn : 0 ≤ effectiveDimension ψ₀.1 := effectiveDimension_nonneg ψ₀.1
  have hexp_le : Real.exp (-effectiveDimension ψ₀.1 / 200) ≤
      Real.exp (-effectiveDimension ψ₀.1 / 400) := Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos (-effectiveDimension ψ₀.1 / 400)]

/-- High-probability concentration of `goodMomentEvent`:
`1 - 5 * exp (-effectiveDimension ψ₀.1 / 400) ≤ P.real (goodMomentEvent lam ψ₀)`. -/
theorem prob_goodMomentEvent_ge {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (ψ₀ : PureState d) :
    1 - 5 * Real.exp (-effectiveDimension ψ₀.1 / 400) ≤ P.real (goodMomentEvent lam ψ₀) := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := one_sub_measureReal_le_of_compl_subset (P := P) (Set.Subset.rfl :
    (goodMomentEvent lam ψ₀)ᶜ ⊆ (goodMomentEvent lam ψ₀)ᶜ)
  linarith [measureReal_compl_goodMomentEvent_le h ψ₀]

/-- Deterministic variance bounds on `goodMomentEvent` (,
`PRL_supplement.tex:188-190`): `67 / 300 < ⟨ΔH²⟩ ≤ ⟨H²⟩ < 1 / 2`. -/
theorem goodMomentEvent.variance_bounds {d : ℕ} {Ω : Type*} {lam : Ω → Fin d → ℝ}
    {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀) :
    67 / 300 < hamiltonianVariance ψ₀.1 (diagonalHamiltonian (lam ω)) ∧
      hamiltonianVariance ψ₀.1 (diagonalHamiltonian (lam ω)) ≤
        expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) ∧
      expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) < 1 / 2 := by
  obtain ⟨h1, h2_lo, h2_hi, _⟩ := hω
  have hvar := hamiltonianVariance_diagonalHamiltonian_eq ψ₀.2 (lam ω)
  have hsq_lt : expectation ψ₀.1 (diagonalHamiltonian (lam ω)) ^ 2 < 1 / 100 := by
    have := abs_lt.mp h1; nlinarith
  exact ⟨by linarith, by linarith [sq_nonneg (expectation ψ₀.1 (diagonalHamiltonian (lam ω)))],
    h2_hi⟩

/-- Deterministic fourth-central-moment bound on `goodMomentEvent`: `√⟨ΔH⁴⟩ ≤ 121 / 100`. -/
theorem goodMomentEvent.sqrt_fourthMoment_le {d : ℕ} {Ω : Type*} {lam : Ω → Fin d → ℝ}
    {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀) :
    Real.sqrt (hamiltonianFourthMoment ψ₀.1 (diagonalHamiltonian (lam ω))) ≤ 121 / 100 := by
  obtain ⟨h1, _, _, hlam⟩ := hω
  have hsum1 : ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 = 1 := isPureStateVec_iff_sum_norm_sq.mp ψ₀.2
  have hm4_le : hamiltonianFourthMoment ψ₀.1 (diagonalHamiltonian (lam ω)) ≤
      (121 / 100 : ℝ) ^ 2 := by
    rw [hamiltonianFourthMoment_diagonalHamiltonian_eq]
    calc
      ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 * (lam ω k - expectation ψ₀.1 (diagonalHamiltonian (lam ω))) ^ 4
        ≤ ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 * (11 / 10 : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have habs : |lam ω k - expectation ψ₀.1 (diagonalHamiltonian (lam ω))| ≤ 11 / 10 := by
            linarith [(abs_sub _ _).trans (add_le_add (hlam k) h1.le)]
          simpa [show |lam ω k - expectation ψ₀.1 (diagonalHamiltonian (lam ω))| ^ 4 =
            (|lam ω k - expectation ψ₀.1 (diagonalHamiltonian (lam ω))| ^ 2) ^ 2 by ring,
            sq_abs, show ((lam ω k - expectation ψ₀.1 (diagonalHamiltonian (lam ω))) ^ 2) ^ 2 =
            (lam ω k - expectation ψ₀.1 (diagonalHamiltonian (lam ω))) ^ 4 by ring] using
            pow_le_pow_left₀ (abs_nonneg _) habs 4
      _ = (121 / 100 : ℝ) ^ 2 := by rw [← Finset.sum_mul, hsum1, one_mul]; norm_num
  exact (Real.sqrt_le_sqrt hm4_le).trans_eq (Real.sqrt_sq (by norm_num))

/-- Deterministic critical-scale lower bound on `goodMomentEvent` (,
`PRL_supplement.tex:192-194`): `1 / 9 < 67 / 430 < criticalScale ψ₀.1 H`. -/
theorem goodMomentEvent.one_div_nine_lt_criticalScale {d : ℕ} {Ω : Type*} {lam : Ω → Fin d → ℝ}
    {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀) :
    1 / 9 < criticalScale ψ₀.1 (diagonalHamiltonian (lam ω)) := by
  have hvar := (goodMomentEvent.variance_bounds hω).1
  have hs4 := goodMomentEvent.sqrt_fourthMoment_le hω
  have hs4_nn := Real.sqrt_nonneg (hamiltonianFourthMoment ψ₀.1 (diagonalHamiltonian (lam ω)))
  rw [criticalScale_def, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 9) (by linarith)]; linarith

/-- Deterministic exit-time lower bound on `goodMomentEvent` (`PRL_supplement.tex:196-198`):
whenever `0 < ε` and `HasFiniteExitTime` holds, `√2 * ε < exitTime ... ε`. -/
theorem goodMomentEvent.sqrt_two_mul_lt_exitTime_of_hasFiniteExitTime {d : ℕ} {Ω : Type*}
    {lam : Ω → Fin d → ℝ} {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀)
    {ε : ℝ} (hε : 0 < ε)
    (hfin : HasFiniteExitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε) :
    Real.sqrt 2 * ε < exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε := by
  have hvar_lt := (goodMomentEvent.variance_bounds hω).2.1.trans_lt
    (goodMomentEvent.variance_bounds hω).2.2
  have hfin' : HasFiniteExitTime (fun t ↦ evolvePureState (diagonalHamiltonian (lam ω))
      (isHermitian_diagonalHamiltonian (lam ω)) t ψ₀) ψ₀ ε := by
    simpa only [evolvePureState_diagonalHamiltonian] using hfin
  have hlt := div_sqrt_lt_exitTime_of_variance_lt (isHermitian_diagonalHamiltonian (lam ω))
    ψ₀ hε hfin' hvar_lt
  simp only [evolvePureState_diagonalHamiltonian] at hlt
  rwa [show ε / Real.sqrt (1 / 2) = Real.sqrt 2 * ε by
    rw [one_div, Real.sqrt_inv, div_inv_eq_mul, mul_comm]] at hlt

/-- Deterministic finiteness and lower bound on `exitTime` on `goodMomentEvent` for all
`0 < ε ≤ 1 / 9`. -/
theorem goodMomentEvent.exitTime_gt_of_le_one_div_nine {d : ℕ} {Ω : Type*}
    {lam : Ω → Fin d → ℝ} {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀)
    {ε : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ 1 / 9) :
    HasFiniteExitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε ∧
      Real.sqrt 2 * ε < exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε := by
  have hfin := hasFiniteExitTime_eigen_of_lt_criticalScale (lam ω) ψ₀ hε
    (hε_hi.trans_lt (goodMomentEvent.one_div_nine_lt_criticalScale hω))
  exact ⟨hfin, goodMomentEvent.sqrt_two_mul_lt_exitTime_of_hasFiniteExitTime hω hε hfin⟩

/-- Deterministic exit-time upper bound on `goodMomentEvent` (,
`PRL_supplement.tex:200-202`): for `0 < ε < 1 / 10`, `exitTime ... ε < 2 * √5 * ε`. -/
theorem goodMomentEvent.exitTime_lt_two_mul_sqrt_five {d : ℕ} {Ω : Type*}
    {lam : Ω → Fin d → ℝ} {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀)
    {ε : ℝ} (hε : 0 < ε) (hε_hi : ε < 1 / 10) :
    exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε < 2 * Real.sqrt 5 * ε := by
  let H := diagonalHamiltonian (lam ω)
  have hcrit : ε < criticalScale ψ₀.1 H := by
    linarith [goodMomentEvent.one_div_nine_lt_criticalScale hω]
  have hle := exitTime_le_div_sqrt_of_lt_criticalScale (isHermitian_diagonalHamiltonian (lam ω))
    ψ₀ hε hcrit
  simp only [evolvePureState_diagonalHamiltonian] at hle
  let c' := hamiltonianVariance ψ₀.1 H -
    (hamiltonianVariance ψ₀.1 H + Real.sqrt (hamiltonianFourthMoment ψ₀.1 H)) * ε
  have hc'_gt : 1 / 20 < c' := by
    have h1 := mul_lt_mul_of_pos_right (goodMomentEvent.variance_bounds hω).1
      (by linarith : 0 < 1 - ε)
    have h2 := mul_le_mul_of_nonneg_right (goodMomentEvent.sqrt_fourthMoment_le hω) hε.le
    dsimp [c']; linarith
  have hsqrt_gt : 1 / (2 * Real.sqrt 5) < Real.sqrt c' := by
    have hsq : (1 / (2 * Real.sqrt 5)) ^ 2 = (1 / 20 : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * Real.sqrt 5)), hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) hc'_gt
  exact hle.trans_lt ((div_lt_div_of_pos_left hε (by positivity) hsqrt_gt).trans_eq (by field_simp))

/-- High-probability variance, critical-scale, and exit-time bounds for an arbitrary pure initial
state `ψ₀` under `IsUniformEigenvalues P lam` (,
`PRL_supplement.tex:451-463`): with probability at least
`1 - 5 * exp (-effectiveDimension ψ₀.1 / 400)`, simultaneously `⟨ΔH²⟩ ≤ ⟨H²⟩ < 1 / 2`,
`1 / 9 < criticalScale ψ₀.1 H`, `√2 * ε < exitTime ... ε` whenever `0 < ε` and
`HasFiniteExitTime`, finiteness and `√2 * ε < exitTime ... ε` for `0 < ε ≤ 1 / 9`, and
`exitTime ... ε < 2 * √5 * ε` for `0 < ε < 1 / 10`. -/
theorem prop_eff_support_hk {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (ψ₀ : PureState d) :
    1 - 5 * Real.exp (-effectiveDimension ψ₀.1 / 400) ≤
      P.real { ω : Ω |
        hamiltonianVariance ψ₀.1 (diagonalHamiltonian (lam ω)) ≤
          expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) ∧
        expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2) < 1 / 2 ∧
        1 / 9 < criticalScale ψ₀.1 (diagonalHamiltonian (lam ω)) ∧
        (∀ ε : ℝ, 0 < ε →
          HasFiniteExitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε →
          Real.sqrt 2 * ε < exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 9 →
          HasFiniteExitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε ∧
          Real.sqrt 2 * ε < exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 10 →
          exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε < 2 * Real.sqrt 5 * ε) } := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  refine (prob_goodMomentEvent_ge h ψ₀).trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  exact ⟨(goodMomentEvent.variance_bounds hω).2.1, (goodMomentEvent.variance_bounds hω).2.2,
    goodMomentEvent.one_div_nine_lt_criticalScale hω,
    fun _ hε0 hfin ↦ goodMomentEvent.sqrt_two_mul_lt_exitTime_of_hasFiniteExitTime hω hε0 hfin,
    fun _ hε0 hε1 ↦ goodMomentEvent.exitTime_gt_of_le_one_div_nine hω hε0 hε1,
    fun _ hε0 hε1 ↦ goodMomentEvent.exitTime_lt_two_mul_sqrt_five hω hε0 hε1⟩

/-- High-probability variance, critical-scale, and exit-time bounds for the uniform superposition
state `uniformSuperpositionPureState hd` (,
`PRL_supplement.tex:186-203`): specialization of `prop_eff_support_hk` (`d_eff = d`). -/
theorem prop_texit_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam) :
    1 - 5 * Real.exp (-(d : ℝ) / 400) ≤
      P.real { ω : Ω |
        hamiltonianVariance (uniformSuperpositionVec d) (diagonalHamiltonian (lam ω)) ≤
          expectation (uniformSuperpositionVec d) (diagonalHamiltonian (lam ω) ^ 2) ∧
        expectation (uniformSuperpositionVec d) (diagonalHamiltonian (lam ω) ^ 2) < 1 / 2 ∧
        1 / 9 < criticalScale (uniformSuperpositionVec d) (diagonalHamiltonian (lam ω)) ∧
        (∀ ε : ℝ, 0 < ε →
          HasFiniteExitTime
            (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε →
          Real.sqrt 2 * ε <
            exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
              (uniformSuperpositionPureState hd) ε) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 9 →
          HasFiniteExitTime
            (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε ∧
          Real.sqrt 2 * ε <
            exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
              (uniformSuperpositionPureState hd) ε) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 10 →
          exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε < 2 * Real.sqrt 5 * ε) } := by
  simpa [effectiveDimension_uniformSuperpositionVec hd] using
    prop_eff_support_hk h (uniformSuperpositionPureState hd)

end MomentConcentrationAndExitTime

/-! ### 5. Propositions S4 & S7 and Counterexample -/

section ShortTimeSeparation

/-- Deterministic separation on `goodMomentEvent`: for `0 < ε < 1 / 9`, `√2 / 9 < exitTime (1 / 9)`
and `ε < d_tr(ψ₀, ψ_t)` on `(exitTime ... ε, max (exitTime ... ε) (√2 / 9)]`. -/
theorem goodMomentEvent.separation_up_to_T {d : ℕ} {Ω : Type*} {lam : Ω → Fin d → ℝ}
    {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 9) :
    Real.sqrt 2 / 9 < exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ (1 / 9) ∧
      ∀ t ∈ Set.Ioc (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε)
        (max (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε) (Real.sqrt 2 / 9)),
        ε < pureTraceDist ψ₀.1 (eigenEvolveVec (lam ω) t ψ₀.1) := by
  have h19 := (goodMomentEvent.exitTime_gt_of_le_one_div_nine hω
    (by norm_num : (0 : ℝ) < 1 / 9) le_rfl).2
  have hT : Real.sqrt 2 / 9 < exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ (1 / 9) := by
    linarith
  refine ⟨hT, fun t ht ↦ ?_⟩
  have hcrit := goodMomentEvent.one_div_nine_lt_criticalScale hω
  have hmono_exit : exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε <
      exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ (1 / 9) := by
    simpa only [evolvePureState_diagonalHamiltonian] using
      exitTime_strictMono_of_lt_criticalScale (isHermitian_diagonalHamiltonian (lam ω))
        ψ₀ hε0 hε_hi hcrit
  simpa only [evolveVec_diagonalHamiltonian] using
    pureTraceDist_gt_of_mem_Ioc_exitTime (isHermitian_diagonalHamiltonian (lam ω)) ψ₀ hε0 hε_hi
      hcrit ⟨by simpa only [evolvePureState_diagonalHamiltonian] using ht.1,
        by simpa only [evolvePureState_diagonalHamiltonian] using
          ht.2.trans (max_le hmono_exit.le hT.le)⟩

/-- Deterministic exit-before-`T` and separation on `(exitTime ... ε, √2 / 9]` on `goodMomentEvent`
whenever `0 < ε ≤ 1 / (9 * √10)`. -/
theorem goodMomentEvent.exitTime_lt_and_separation {d : ℕ} {Ω : Type*} {lam : Ω → Fin d → ℝ}
    {ψ₀ : PureState d} {ω : Ω} (hω : ω ∈ goodMomentEvent lam ψ₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / (9 * Real.sqrt 10)) :
    exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε < Real.sqrt 2 / 9 ∧
      ∀ t ∈ Set.Ioc (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε) (Real.sqrt 2 / 9),
        ε < pureTraceDist ψ₀.1 (eigenEvolveVec (lam ω) t ψ₀.1) := by
  have hsqrt10_gt : (10 : ℝ) < 9 * Real.sqrt 10 := by
    have hsq : (10 : ℝ) ^ 2 < (9 * Real.sqrt 10) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  have hε_lt_10 : ε < 1 / 10 := hε_hi.trans_lt (one_div_lt_one_div_of_lt (by norm_num) hsqrt10_gt)
  have hexit_lt := goodMomentEvent.exitTime_lt_two_mul_sqrt_five hω hε0 hε_lt_10
  have hprod_eq : 2 * Real.sqrt 5 * (1 / (9 * Real.sqrt 10)) = Real.sqrt 2 / 9 := by
    have h5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [show Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
    field_simp [h5_ne, h2_ne]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexit_lt_T : exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε < Real.sqrt 2 / 9 :=
    hexit_lt.trans_le ((mul_le_mul_of_nonneg_left hε_hi (by positivity)).trans_eq hprod_eq)
  have hsep := (goodMomentEvent.separation_up_to_T hω hε0 (by linarith)).2
  exact ⟨hexit_lt_T, fun t ht ↦ hsep t ⟨ht.1, ht.2.trans (le_max_right _ _)⟩⟩

/-- Short-time trace-distance separation past `t_exit(ε)` up to `max (t_exit(ε)) (√2 / 9)` for
any pure initial state `ψ₀` (, `PRL_supplement.tex:465-471`), valid for
all `0 < ε < 1 / 9` with probability `≥ 1 - 5 * exp (-effectiveDimension ψ₀.1 / 400)`. -/
theorem prop_200_eta_separation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam)
    (ψ₀ : PureState d) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 9) :
    1 - 5 * Real.exp (-effectiveDimension ψ₀.1 / 400) ≤
      P.real { ω : Ω |
        Real.sqrt 2 / 9 < exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ (1 / 9) ∧
        ∀ t ∈ Set.Ioc (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε)
          (max (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε) (Real.sqrt 2 / 9)),
          ε < pureTraceDist ψ₀.1 (eigenEvolveVec (lam ω) t ψ₀.1) } := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  exact (prob_goodMomentEvent_ge h ψ₀).trans
    (MeasureTheory.measureReal_mono fun _ hω ↦ goodMomentEvent.separation_up_to_T hω hε0 hε_hi)

/-- Short-time trace-distance separation past `t_exit(ε)` up to `max (t_exit(ε)) (√2 / 9)` for
the uniform superposition state (, `PRL_supplement.tex:229-235`), valid for all
`0 < ε < 1 / 9` with probability `≥ 1 - 5 * exp (-d / 400)`. -/
theorem prop_200_separation {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 9) :
    1 - 5 * Real.exp (-(d : ℝ) / 400) ≤
      P.real { ω : Ω |
        Real.sqrt 2 / 9 <
          exitTime (fun s ↦ eigenEvolvePureState (lam ω) s (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) (1 / 9) ∧
        ∀ t ∈ Set.Ioc
          (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε)
          (max (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε) (Real.sqrt 2 / 9)),
          ε < pureTraceDist (uniformSuperpositionVec d)
            (eigenEvolveVec (lam ω) t (uniformSuperpositionVec d)) } := by
  simpa [effectiveDimension_uniformSuperpositionVec hd] using
    prop_200_eta_separation h (uniformSuperpositionPureState hd) hε0 hε_hi

/-- Short-time exit and separation up to `T = √2 / 9` for any pure initial state `ψ₀`
(, `PRL_supplement.tex:465-471`): for `0 < ε ≤ 1 / (9 * √10)`,
`t_exit(ε) < √2 / 9` and `d_tr > ε` on `(t_exit(ε), √2 / 9]` with probability
`≥ 1 - 5 * exp (-effectiveDimension ψ₀.1 / 400)`. -/
theorem prop_200_eta {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ} (h : IsUniformEigenvalues P lam)
    (ψ₀ : PureState d) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / (9 * Real.sqrt 10)) :
    1 - 5 * Real.exp (-effectiveDimension ψ₀.1 / 400) ≤
      P.real { ω : Ω |
        exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε < Real.sqrt 2 / 9 ∧
        ∀ t ∈ Set.Ioc (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε)
          (Real.sqrt 2 / 9),
          ε < pureTraceDist ψ₀.1 (eigenEvolveVec (lam ω) t ψ₀.1) } := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  exact (prob_goodMomentEvent_ge h ψ₀).trans
    (MeasureTheory.measureReal_mono fun _ hω ↦
      goodMomentEvent.exitTime_lt_and_separation hω hε0 hε_hi)

/-- Short-time exit and separation up to `T = √2 / 9` for the uniform superposition state
(, `PRL_supplement.tex:229-235`): specialization of `prop_200_eta` to
`uniformSuperpositionPureState hd` for `0 < ε ≤ 1 / (9 * √10)`. -/
theorem prop_200 {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / (9 * Real.sqrt 10)) :
    1 - 5 * Real.exp (-(d : ℝ) / 400) ≤
      P.real { ω : Ω |
        exitTime (fun s ↦ eigenEvolvePureState (lam ω) s (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) ε < Real.sqrt 2 / 9 ∧
        ∀ t ∈ Set.Ioc
          (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε) (Real.sqrt 2 / 9),
          ε < pureTraceDist (uniformSuperpositionVec d)
            (eigenEvolveVec (lam ω) t (uniformSuperpositionVec d)) } := by
  simpa [effectiveDimension_uniformSuperpositionVec hd] using
    prop_200_eta h (uniformSuperpositionPureState hd) hε0 hε_hi

/-- Counterexample to the un-narrowed `t_exit(ε) < T` assertion of
(`PRL_supplement.tex:229-231`): at `d = 800`, `ψ₀ = uniformSuperpositionPureState`, and
`ε = 1 / 10 < 1 / 9`, the probability under `uniformCubeMeasure 800` that
`exitTime ... (1 / 10) < √2 / 9` is strictly smaller than `1 - 5 * exp (-800 / 400)`. -/
theorem counterexample_prop200_exitTime_lt :
    let ψ₀ := uniformSuperpositionPureState (by norm_num : 1 ≤ 800)
    (uniformCubeMeasure 800).real
      { ω : Fin 800 → ℝ |
        exitTime (fun t ↦ eigenEvolvePureState ω t ψ₀) ψ₀ (1 / 10) < Real.sqrt 2 / 9 } <
      1 - 5 * Real.exp (-(800 : ℝ) / 400) := by
  intro ψ₀
  let P := uniformCubeMeasure 800
  have hU : IsUniformEigenvalues P id := isUniformEigenvalues_uniformCubeMeasure 800
  let T : ℝ := Real.sqrt 2 / 9
  let E_tail : Set (Fin 800 → ℝ) :=
    { ω | (81 / 200 : ℝ) < expectation ψ₀.1 (diagonalHamiltonian ω ^ 2) }
  have hsub : { ω : Fin 800 → ℝ |
      exitTime (fun t ↦ eigenEvolvePureState ω t ψ₀) ψ₀ (1 / 10) < T } ⊆
      (goodMomentEvent id ψ₀)ᶜ ∪ E_tail := by
    intro ω hω_lt
    by_cases hgood : ω ∈ goodMomentEvent id ψ₀
    · right; change (81 / 200 : ℝ) < expectation ψ₀.1 (diagonalHamiltonian ω ^ 2)
      by_contra! hle
      have hfin : HasFiniteExitTime (fun t ↦ eigenEvolvePureState ω t ψ₀) ψ₀ (1 / 10) :=
        (goodMomentEvent.exitTime_gt_of_le_one_div_nine hgood (by norm_num) (by norm_num)).1
      rcases (csInf_lt_iff (bddBelow_exitTimeSet _ ψ₀ (1 / 10)) hfin).mp hω_lt with
        ⟨t, ⟨ht0, htd⟩, htT⟩
      rw [PureState.dist_eq, eigenEvolvePureState_coe] at htd
      have hlip := pureTraceDist_evolveVec_sub_le_sqrt_expectation_sq
        (isHermitian_diagonalHamiltonian ω) ψ₀.2 0 t
      rw [evolveVec_zero, evolveVec_diagonalHamiltonian, sub_zero, abs_of_pos ht0] at hlip
      have hmul1 : Real.sqrt (expectation ψ₀.1 (diagonalHamiltonian ω ^ 2)) * t <
          Real.sqrt (81 / 200) * T :=
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) ht0.le).trans_lt
          (mul_lt_mul_of_pos_left htT (Real.sqrt_pos.mpr (by norm_num)))
      have hsq_eq : (Real.sqrt (81 / 200) * T) ^ 2 = (1 / 10 : ℝ) ^ 2 := by
        dsimp [T]
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 81 / 200),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have heq10 : Real.sqrt (81 / 200) * T = 1 / 10 := by
        nlinarith [(by positivity : 0 ≤ Real.sqrt (81 / 200) * T)]
      linarith
    · exact Or.inl hgood
  have hgood_compl : P.real (goodMomentEvent id ψ₀)ᶜ ≤ 4 * Real.exp (-4) := by
    have hb := measureReal_compl_goodMomentEvent_le_sharp hU ψ₀
    rw [uniformSuperpositionPureState_coe,
      effectiveDimension_uniformSuperpositionVec (by norm_num : 1 ≤ 800)] at hb
    exact hb.trans_eq (by norm_num)
  have htail_le : P.real E_tail ≤ Real.exp (-4) := by
    let w : Fin 800 → ℝ := fun _ ↦ (1 / 800 : ℝ)
    have hmean : ∑ k : Fin 800, w k * ∫ ω' : Fin 800 → ℝ, (id ω' k) ^ 2 ∂P = 1 / 3 := by
      simp_rw [fun k ↦ integral_sq_of_isUniform_neg_one_one (hU.2 k)]; simp [w, Finset.sum_const]
    have hE_sub : E_tail ⊆ {ω | (43 / 600 : ℝ) ≤ ∑ k : Fin 800, w k * (id ω k) ^ 2 -
        ∑ k : Fin 800, w k * ∫ ω' : Fin 800 → ℝ, (id ω' k) ^ 2 ∂P} := fun ω hω ↦ by
      change (81 / 200 : ℝ) < expectation ψ₀.1 (diagonalHamiltonian ω ^ 2) at hω
      rw [expectation_diagonalHamiltonian_pow] at hω
      have hsumX : ∑ k : Fin 800, ‖ψ₀.1 k‖ ^ 2 * (ω k) ^ 2 =
          ∑ k : Fin 800, w k * (id ω k) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by
        rw [uniformSuperpositionPureState_coe,
          norm_uniformSuperpositionVec_apply_sq (by norm_num : 1 ≤ 800)]; rfl
      rw [hsumX] at hω
      change (43 / 600 : ℝ) ≤ ∑ k : Fin 800, w k * (id ω k) ^ 2 -
        ∑ k : Fin 800, w k * ∫ ω' : Fin 800 → ℝ, (id ω' k) ^ 2 ∂P
      rw [hmean]; linarith
    have hb := hoeffding_weighted_comp hU w (fun _ ↦ by norm_num) (f := fun x ↦ x ^ 2)
      (measurable_id.pow_const 2) (lo := 0) (hi := 1)
      (fun x hx ↦ ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩) (by norm_num : (0 : ℝ) ≤ 43 / 600)
    refine (MeasureTheory.measureReal_mono hE_sub).trans (hb.trans (Real.exp_le_exp.mpr ?_))
    simp [w, Finset.sum_const]; norm_num
  have he2_gt : (7 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [Real.exp_one_gt_d9]
  have he4_gt : (49 : ℝ) < Real.exp 4 := by
    rw [show Real.exp 4 = (Real.exp 2) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  have h_em2 : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg]; exact (inv_strictAnti₀ (by norm_num) he2_gt).trans_eq (by norm_num)
  have h_em4 : Real.exp (-4) < 1 / 49 := by
    rw [Real.exp_neg]; exact (inv_strictAnti₀ (by norm_num) he4_gt).trans_eq (by norm_num)
  have hprob_le : P.real { ω : Fin 800 → ℝ |
      exitTime (fun t ↦ eigenEvolvePureState ω t ψ₀) ψ₀ (1 / 10) < T } ≤ 5 * Real.exp (-4) := by
    linarith [MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top P _),
      MeasureTheory.measureReal_union_le (μ := P) (goodMomentEvent id ψ₀)ᶜ E_tail]
  rw [show -(800 : ℝ) / 400 = -2 by norm_num]; linarith

end ShortTimeSeparation

end Papers.arxiv_2601_10409

end
