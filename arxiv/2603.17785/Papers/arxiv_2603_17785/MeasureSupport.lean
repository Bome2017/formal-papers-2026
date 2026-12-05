module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Radon Signed Measure Support, Weak* Convergence, and Total-Variation Subdifferential

Provides the measure-theoretic foundations used in Section 2 of *A Dual Certificate Approach to
Sparsity in Infinite-Width Shallow Neural Networks* (`arXiv:2603.17785`): topological support of
signed Radon measures, finite Dirac decompositions, sequential weak* compactness and lower
semicontinuity of the total variation norm, and the characterization of the predual subdifferential
`∂‖μ‖_TV` in `C(K, ℝ)`.

## Main declarations

- **Radon support and Dirac decompositions**: `radonSupport`, `isClosed_radonSupport`,
  `radonSupport_zero`, `radonSupport_dirac`, `eq_sum_dirac_of_radonSupport_subset`,
  `toContinuousMapDual_sum_dirac`, `sum_dirac_apply_singleton`, `norm_sum_dirac_of_injOn`.
- **Weak* convergence and compactness**: `WeakStarTendsto`, `weakStarTendsto_iff`,
  `exists_weakStarTendsto_subseq_of_norm_le`, `norm_le_of_weakStarTendsto_of_eventually_le`.
- **Total-variation subdifferential and support localization**: `tvSubdiff`,
  `tvSubdiff_eq_tauCeti_subdifferential`, `apply_eq_one_of_mem_support_posPart`,
  `apply_eq_neg_one_of_mem_support_negPart`, `radonSupport_subset_of_mem_tvSubdiff`,
  `apply_eq_sign_of_singleton_ne_zero`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.17785`, Section 2.1).

- Total variation norm and subdifferential characterization — `tvSubdiff`,
  `tvSubdiff_eq_tauCeti_subdifferential`.
- Support containment from dual subgradients (core of `lemma:support`) —
  `radonSupport_subset_of_mem_tvSubdiff`, `apply_eq_sign_of_singleton_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section BasicSupport

variable {K : Type*} [MeasurableSpace K]

/-- The total variation measure decomposes as `posPart + negPart`. -/
theorem totalVariation_eq_add_parts (μ : RadonSignedMeasure K) :
    μ.toSignedMeasure.totalVariation =
      μ.toSignedMeasure.toJordanDecomposition.posPart +
        μ.toSignedMeasure.toJordanDecomposition.negPart := rfl

private lemma apply_sum_radonSignedMeasure {ι : Type*} (s : Finset ι)
    (f : ι → RadonSignedMeasure K) (E : Set K) :
    (∑ i ∈ s, f i) E = ∑ i ∈ s, (f i) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, RadonSignedMeasure.add_apply, ih]

private lemma signedMeasure_apply_eq_sub_parts (μ : RadonSignedMeasure K) {E : Set K}
    (hE : MeasurableSet E) :
    μ E = μ.toSignedMeasure.toJordanDecomposition.posPart.real E -
      μ.toSignedMeasure.toJordanDecomposition.negPart.real E := by
  conv_lhs =>
    rw [← RadonSignedMeasure.coe_toSignedMeasure,
      ← μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
  change (μ.toSignedMeasure.toJordanDecomposition.posPart.toSignedMeasure -
    μ.toSignedMeasure.toJordanDecomposition.negPart.toSignedMeasure) E = _
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE]

end BasicSupport

section TopologicalSupport

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]

/-- Topological support of a finite signed Radon measure, defined as the support of its total
variation measure. -/
def radonSupport (μ : RadonSignedMeasure K) : Set K :=
  μ.toSignedMeasure.totalVariation.support

theorem radonSupport_def (μ : RadonSignedMeasure K) :
    radonSupport μ = μ.toSignedMeasure.totalVariation.support := by
  rw [radonSupport]

/-- The support of a signed Radon measure is closed. -/
theorem isClosed_radonSupport (μ : RadonSignedMeasure K) : IsClosed (radonSupport μ) := by
  rw [radonSupport_def]
  exact Measure.isClosed_support

/-- The support of the zero signed Radon measure is empty. -/
@[simp]
theorem radonSupport_zero : radonSupport (0 : RadonSignedMeasure K) = ∅ := by
  rw [radonSupport_def, RadonSignedMeasure.toSignedMeasure_zero]
  have hjd : (0 : SignedMeasure K).toJordanDecomposition =
      ⟨0, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [SignedMeasure.totalVariation, hjd]

end TopologicalSupport

section DiracSupport

variable {K : Type*} [TopologicalSpace K] [T1Space K] [MeasurableSpace K] [OpensMeasurableSpace K]

/-- The support of a Dirac point mass is the singleton `{x}`. -/
@[simp]
theorem radonSupport_dirac (x : K) : radonSupport (RadonSignedMeasure.dirac x) = {x} := by
  rw [radonSupport_def, RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
  have htv : (Measure.dirac x).toSignedMeasure.totalVariation = Measure.dirac x := by
    have hjd : (Measure.dirac x).toSignedMeasure.toJordanDecomposition =
        ⟨Measure.dirac x, 0, Measure.MutuallySingular.zero_right⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
    simp [SignedMeasure.totalVariation, hjd]
  rw [htv, Measure.support_dirac, isClosed_singleton.closure_eq]

end DiracSupport

section SecondCountableSupport

variable {K : Type*} [TopologicalSpace K] [SecondCountableTopology K] [MeasurableSpace K]

/-- Total variation measure of the complement of `radonSupport μ` vanishes. -/
theorem totalVariation_compl_radonSupport (μ : RadonSignedMeasure K) :
    μ.toSignedMeasure.totalVariation (radonSupport μ)ᶜ = 0 := by
  rw [radonSupport_def]
  exact Measure.measure_compl_support

end SecondCountableSupport

section RadonSupport

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A signed Radon measure whose support is contained in a finite set `S` is a finite linear
combination of Dirac masses supported in `S`. -/
theorem eq_sum_dirac_of_radonSupport_subset (μ : RadonSignedMeasure K) (S : Finset K)
    (hS : radonSupport μ ⊆ (S : Set K)) :
    μ = ∑ x ∈ S, μ {x} • RadonSignedMeasure.dirac x := by
  classical
  have hcompl : μ.toSignedMeasure.totalVariation (S : Set K)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hS) (totalVariation_compl_radonSupport μ)
  have hpos_compl : μ.toSignedMeasure.toJordanDecomposition.posPart (S : Set K)ᶜ = 0 := by
    rw [totalVariation_eq_add_parts] at hcompl
    exact (add_eq_zero.mp hcompl).1
  have hneg_compl : μ.toSignedMeasure.toJordanDecomposition.negPart (S : Set K)ᶜ = 0 := by
    rw [totalVariation_eq_add_parts] at hcompl
    exact (add_eq_zero.mp hcompl).2
  apply RadonSignedMeasure.ext
  ext E hE
  have hμE : μ.toSignedMeasure E = μ.toSignedMeasure (E ∩ (S : Set K)) := by
    have hsplit : E = (E ∩ (S : Set K)) ∪ (E ∩ (S : Set K)ᶜ) := by
      ext y; by_cases hy : y ∈ (S : Set K) <;> simp
    have hdisj : Disjoint (E ∩ (S : Set K)) (E ∩ (S : Set K)ᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have hSmeas : MeasurableSet (S : Set K) := S.measurableSet
    have hzero : μ.toSignedMeasure (E ∩ (S : Set K)ᶜ) = 0 := by
      rw [RadonSignedMeasure.coe_toSignedMeasure,
        signedMeasure_apply_eq_sub_parts μ (hE.inter hSmeas.compl)]
      have h1 : μ.toSignedMeasure.toJordanDecomposition.posPart (E ∩ (S : Set K)ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right hpos_compl
      have h2 : μ.toSignedMeasure.toJordanDecomposition.negPart (E ∩ (S : Set K)ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right hneg_compl
      simp [measureReal_def, h1, h2]
    conv_lhs => rw [hsplit]
    rw [VectorMeasure.of_union hdisj (hE.inter hSmeas) (hE.inter hSmeas.compl), hzero, add_zero]
  have hfin : E ∩ (S : Set K) = ⋃ x ∈ S, (if x ∈ E then ({x} : Set K) else ∅) := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_iUnion]
    constructor
    · rintro ⟨hyE, hyS⟩; exact ⟨y, hyS, by simp [hyE]⟩
    · rintro ⟨x, hxS, hy⟩
      split_ifs at hy with hxE
      · subst hy; exact ⟨hxE, hxS⟩
      · exact hy.elim
  have hsum : μ.toSignedMeasure (E ∩ (S : Set K)) =
      ∑ x ∈ S, if x ∈ E then μ {x} else 0 := by
    rw [hfin]
    have hpair : (S : Set K).PairwiseDisjoint (fun x ↦ if x ∈ E then ({x} : Set K) else ∅) := by
      intro x _ y _ hxy
      change Disjoint (if x ∈ E then ({x} : Set K) else ∅) (if y ∈ E then ({y} : Set K) else ∅)
      split_ifs <;> simp [hxy]
    have hmeas : ∀ x ∈ S, MeasurableSet (if x ∈ E then ({x} : Set K) else ∅) := by
      intro x _; split_ifs
      · exact measurableSet_singleton x
      · exact MeasurableSet.empty
    rw [VectorMeasure.of_biUnion_finset hpair hmeas]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · exact rfl
    · exact μ.toSignedMeasure.empty
  have hrhs : (∑ x ∈ S, μ {x} • RadonSignedMeasure.dirac x).toSignedMeasure E =
      ∑ x ∈ S, if x ∈ E then μ {x} else 0 := by
    rw [RadonSignedMeasure.coe_toSignedMeasure, apply_sum_radonSignedMeasure]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RadonSignedMeasure.smul_apply, RadonSignedMeasure.dirac_apply x hE]
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hμE, hsum, hrhs]

/-- Evaluating the continuous dual pairing of a finite sum of weighted Dirac masses. -/
@[simp]
theorem toContinuousMapDual_sum_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → K)
    (f : C(K, ℝ)) :
    (∑ i ∈ s, c i • RadonSignedMeasure.dirac (w i)).toContinuousMapDual f =
      ∑ i ∈ s, c i * f (w i) := by
  have hlin : (∑ i ∈ s, c i • RadonSignedMeasure.dirac (w i)).toContinuousMapDual =
      ∑ i ∈ s, c i • (RadonSignedMeasure.dirac (w i)).toContinuousMapDual := by
    simp
  rw [hlin]
  simp [RadonSignedMeasure.toContinuousMapDual_dirac]

/-- Applying a finite sum of weighted Dirac masses to a singleton `{w i}` when `w` is injective
on `s`. -/
theorem sum_dirac_apply_singleton {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → K)
    (hinj : Set.InjOn w (s : Set ι)) {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, c j • RadonSignedMeasure.dirac (w j)) {w i} = c i := by
  rw [apply_sum_radonSignedMeasure, Finset.sum_eq_single i]
  · rw [RadonSignedMeasure.smul_apply,
      RadonSignedMeasure.dirac_apply (w i) (measurableSet_singleton (w i))]
    simp
  · intro j hj hji
    rw [RadonSignedMeasure.smul_apply,
      RadonSignedMeasure.dirac_apply (w j) (measurableSet_singleton (w i))]
    have hne : w j ≠ w i := fun h ↦ hji (hinj hj hi h)
    simp [hne]
  · intro h; exact absurd hi h

/-- Total variation norm of a finite linear combination of Dirac masses at distinct points. -/
theorem norm_sum_dirac_of_injOn {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → K)
    (hinj : Set.InjOn w (s : Set ι)) :
    ‖∑ i ∈ s, c i • RadonSignedMeasure.dirac (w i)‖ = ∑ i ∈ s, |c i| := by
  classical
  apply le_antisymm
  · calc ‖∑ i ∈ s, c i • RadonSignedMeasure.dirac (w i)‖
      _ ≤ ∑ i ∈ s, ‖c i • RadonSignedMeasure.dirac (w i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |c i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, RadonSignedMeasure.norm_dirac, mul_one]
  · by_cases hs : s.Nonempty
    · let μ := ∑ i ∈ s, c i • RadonSignedMeasure.dirac (w i)
      have hsep : ∀ i ∈ s, ∃ r : ℝ, 0 < r ∧ ∀ j ∈ s, j ≠ i → r ≤ dist (w i) (w j) := by
        intro i hi
        by_cases hother : (s.erase i).Nonempty
        · refine ⟨(s.erase i).inf' hother (fun j ↦ dist (w i) (w j)), ?_, ?_⟩
          · rw [Finset.lt_inf'_iff]
            intro j hj
            rw [Finset.mem_erase] at hj
            exact dist_pos.mpr fun heq ↦ hj.1 (hinj hj.2 hi heq.symm)
          · intro j hj hji
            exact Finset.inf'_le (fun j ↦ dist (w i) (w j)) (Finset.mem_erase.mpr ⟨hji, hj⟩)
        · refine ⟨1, zero_lt_one, fun j hj hji ↦ ?_⟩
          exact absurd ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩ hother
      choose r hr_pos hr_le using hsep
      let rmin : ℝ := s.inf' hs (fun i ↦ if hi : i ∈ s then r i hi else 1)
      have hrmin_pos : 0 < rmin := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        simp only [hi, dite_true]
        exact hr_pos i hi
      let δ : ℝ := rmin / 2
      have hδ_pos : 0 < δ := half_pos hrmin_pos
      have hδ_le : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → 2 * δ ≤ dist (w i) (w j) := by
        intro i hi j hj hji
        have h1 : rmin ≤ r i hi := by
          have hinf := Finset.inf'_le (fun k ↦ if hk : k ∈ s then r k hk else 1) hi
          simpa only [hi, dite_true] using hinf
        have h2 : r i hi ≤ dist (w i) (w j) := hr_le i hi j hj hji
        have hδ_eq : 2 * δ = rmin := by dsimp [δ]; ring
        linarith
      let φ : C(K, ℝ) :=
        ⟨fun x ↦ ∑ i ∈ s, (if 0 ≤ c i then (1 : ℝ) else -1) *
            max 0 (1 - dist x (w i) / δ), by
          fun_prop⟩
      have hφ_norm : ‖φ‖ ≤ 1 := by
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x
        change |∑ i ∈ s, (if 0 ≤ c i then (1 : ℝ) else -1) *
            max 0 (1 - dist x (w i) / δ)| ≤ 1
        by_cases hex : ∃ i ∈ s, dist x (w i) < δ
        · obtain ⟨i₀, hi₀, hx₀⟩ := hex
          have hother : ∀ j ∈ s, j ≠ i₀ → max 0 (1 - dist x (w j) / δ) = 0 := by
            intro j hj hji
            have htri : 2 * δ ≤ dist (w j) x + dist x (w i₀) := by
              calc 2 * δ ≤ dist (w j) (w i₀) := hδ_le j hj i₀ hi₀ hji.symm
                _ ≤ dist (w j) x + dist x (w i₀) := dist_triangle _ _ _
            have hxj : δ ≤ dist x (w j) := by rw [dist_comm]; linarith
            have hdiv : 1 ≤ dist x (w j) / δ := (one_le_div hδ_pos).mpr hxj
            exact max_eq_left (by linarith)
          rw [Finset.sum_eq_single i₀]
          · rw [abs_mul]
            have hsgn : |(if 0 ≤ c i₀ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
            rw [hsgn, one_mul, abs_of_nonneg (le_max_left _ _)]
            have hdiv0 : 0 ≤ dist x (w i₀) / δ := div_nonneg dist_nonneg hδ_pos.le
            exact max_le (by norm_num) (by linarith)
          · intro j hj hji; rw [hother j hj hji, mul_zero]
          · intro h; exact absurd hi₀ h
        · push Not at hex
          have hzero : ∀ j ∈ s, max 0 (1 - dist x (w j) / δ) = 0 := fun j hj ↦
            max_eq_left (by
              have : 1 ≤ dist x (w j) / δ := (one_le_div hδ_pos).mpr (hex j hj)
              linarith)
          have hsum0 : (∑ i ∈ s, (if 0 ≤ c i then (1 : ℝ) else -1) *
              max 0 (1 - dist x (w i) / δ)) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]
          rw [hsum0, abs_zero]; exact zero_le_one
      have hφ_eval : ∀ i ∈ s, φ (w i) = if 0 ≤ c i then 1 else -1 := by
        intro i hi
        change ∑ j ∈ s, (if 0 ≤ c j then (1 : ℝ) else -1) *
            max 0 (1 - dist (w i) (w j) / δ) = _
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          have h2 : 2 * δ ≤ dist (w i) (w j) := hδ_le i hi j hj hji
          have h1 : 1 ≤ dist (w i) (w j) / δ := (one_le_div hδ_pos).mpr (by linarith)
          rw [max_eq_left (by linarith), mul_zero]
        · intro h; exact absurd hi h
      have hpair : μ.toContinuousMapDual φ = ∑ i ∈ s, |c i| := by
        change (∑ i ∈ s, c i • RadonSignedMeasure.dirac (w i)).toContinuousMapDual φ = _
        rw [toContinuousMapDual_sum_dirac]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hφ_eval i hi]
        split_ifs with hc
        · rw [mul_one, abs_of_nonneg hc]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hc)]
      calc ∑ i ∈ s, |c i| = μ.toContinuousMapDual φ := hpair.symm
        _ ≤ |μ.toContinuousMapDual φ| := le_abs_self _
        _ = ‖μ.toContinuousMapDual φ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖μ.toContinuousMapDual‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖μ‖ * ‖φ‖ := by rw [LinearIsometry.norm_map]
        _ ≤ ‖μ‖ * 1 := mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg μ)
        _ = ‖μ‖ := mul_one _
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs; simp

/-! ### Weak* convergence, sequential Banach–Alaoglu compactness, and lower semicontinuity -/

/-- Weak* convergence of a sequence of signed Radon measures on `K`, induced via the
Riesz–Markov–Kakutani isometry into `WeakDual ℝ C(K, ℝ)`. -/
def WeakStarTendsto (μ : ℕ → RadonSignedMeasure K) (μ₀ : RadonSignedMeasure K) : Prop :=
  Tendsto (fun n ↦ StrongDual.toWeakDual (μ n).toContinuousMapDual) atTop
    (𝓝 (StrongDual.toWeakDual μ₀.toContinuousMapDual))

theorem weakStarTendsto_def (μ : ℕ → RadonSignedMeasure K) (μ₀ : RadonSignedMeasure K) :
    WeakStarTendsto μ μ₀ =
      Tendsto (fun n ↦ StrongDual.toWeakDual (μ n).toContinuousMapDual) atTop
        (𝓝 (StrongDual.toWeakDual μ₀.toContinuousMapDual)) := by
  rw [WeakStarTendsto]

/-- Weak* convergence is equivalent to convergence of integrals against every continuous test
function `f ∈ C(K, ℝ)`. -/
@[simp]
theorem weakStarTendsto_iff {μ : ℕ → RadonSignedMeasure K} {μ₀ : RadonSignedMeasure K} :
    WeakStarTendsto μ μ₀ ↔
      ∀ f : C(K, ℝ), Tendsto (fun n ↦ (μ n).toContinuousMapDual f) atTop
        (𝓝 (μ₀.toContinuousMapDual f)) := by
  rw [weakStarTendsto_def]
  exact WeakBilin.tendsto_iff_forall_eval_tendsto _
    (fun f g h ↦ DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun h x)

/-- Sequential Banach–Alaoglu compactness for TV-bounded sequences of signed Radon measures on a
compact metric space `K`. -/
theorem exists_weakStarTendsto_subseq_of_norm_le {μ : ℕ → RadonSignedMeasure K} {R : ℝ}
    (hbd : ∀ n, ‖μ n‖ ≤ R) :
    ∃ (μ₀ : RadonSignedMeasure K) (φ : ℕ → ℕ), StrictMono φ ∧
      WeakStarTendsto (μ ∘ φ) μ₀ := by
  have hcomp : IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) R) :=
    WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := C(K, ℝ)) (0 : StrongDual ℝ C(K, ℝ)) R
  have hmem : ∀ n, StrongDual.toWeakDual (μ n).toContinuousMapDual ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) R := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖(μ n).toContinuousMapDual‖ ≤ R
    rw [LinearIsometry.norm_map]
    exact hbd n
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hcomp hmem
  refine ⟨signedRieszMarkovEquiv L.toStrongDual, φ, hφ_mono, ?_⟩
  rw [weakStarTendsto_def]
  have hEq : StrongDual.toWeakDual (signedRieszMarkovEquiv L.toStrongDual).toContinuousMapDual =
      L := by
    rw [← signedRieszMarkovEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hEq]
  exact hφ_lim

/-- Weak* lower semicontinuity of the total variation norm: if `μ n ⇀* μ₀` and eventually
`‖μ n‖ ≤ B`, then `‖μ₀‖ ≤ B`. -/
theorem norm_le_of_weakStarTendsto_of_eventually_le {μ : ℕ → RadonSignedMeasure K}
    {μ₀ : RadonSignedMeasure K} {B : ℝ} (hlim : WeakStarTendsto μ μ₀)
    (hB : ∀ᶠ n in atTop, ‖μ n‖ ≤ B) :
    ‖μ₀‖ ≤ B := by
  rw [← LinearIsometry.norm_map (RadonSignedMeasure.toContinuousMapDual (K := K)) μ₀]
  have hB0 : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hB.exists
    exact (norm_nonneg (μ n)).trans hn
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun f ↦ ?_
  have hf : Tendsto (fun n ↦ ‖(μ n).toContinuousMapDual f‖) atTop
      (𝓝 ‖μ₀.toContinuousMapDual f‖) :=
    (weakStarTendsto_iff.mp hlim f).norm
  have hle : ∀ᶠ n in atTop, ‖(μ n).toContinuousMapDual f‖ ≤ B * ‖f‖ := by
    filter_upwards [hB] with n hn
    calc ‖(μ n).toContinuousMapDual f‖
      _ ≤ ‖(μ n).toContinuousMapDual‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖μ n‖ * ‖f‖ := by rw [LinearIsometry.norm_map]
      _ ≤ B * ‖f‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg f)
  exact le_of_tendsto hf hle

/-! ### Predual subdifferential of the total variation norm and support localization -/

/-- Predual subdifferential of the total variation norm in `C(K, ℝ)`:
`∂‖μ‖_TV = {φ ∈ C(K, ℝ) | ‖φ‖_∞ ≤ 1 ∧ ∫ φ dμ = ‖μ‖_TV}`. -/
def tvSubdiff (μ : RadonSignedMeasure K) : Set C(K, ℝ) :=
  {φ : C(K, ℝ) | ‖φ‖ ≤ 1 ∧ μ.toContinuousMapDual φ = ‖μ‖}

theorem tvSubdiff_def (μ : RadonSignedMeasure K) :
    tvSubdiff μ = {φ : C(K, ℝ) | ‖φ‖ ≤ 1 ∧ μ.toContinuousMapDual φ = ‖μ‖} := by
  rw [tvSubdiff]

@[simp]
theorem mem_tvSubdiff_iff {μ : RadonSignedMeasure K} {φ : C(K, ℝ)} :
    φ ∈ tvSubdiff μ ↔ ‖φ‖ ≤ 1 ∧ μ.toContinuousMapDual φ = ‖μ‖ := by
  rw [tvSubdiff_def, Set.mem_ofPred_eq]

/-- `tvSubdiff μ` coincides with the canonical `TauCeti.subdifferential` of `ν ↦ ‖ν‖` with respect
to the bilinear duality pairing `B(ν, φ) = ∫ φ dν`. -/
theorem tvSubdiff_eq_tauCeti_subdifferential (μ : RadonSignedMeasure K) :
    let B : RadonSignedMeasure K →ₗ[ℝ] C(K, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun ν ↦ ν.toContinuousMapDual.toLinearMap
        map_add' := fun ν₁ ν₂ ↦ by ext f; simp
        map_smul' := fun c ν ↦ by ext f; simp }
    tvSubdiff μ = TauCeti.subdifferential B (fun ν ↦ (‖ν‖ : EReal)) μ := by
  intro B
  ext φ
  rw [mem_tvSubdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · rintro ⟨hφ, heq⟩ ν
    change ‖μ‖ + (ν - μ).toContinuousMapDual φ ≤ ‖ν‖
    have hsub : (ν - μ).toContinuousMapDual φ =
        ν.toContinuousMapDual φ - μ.toContinuousMapDual φ := by
      rw [← LinearIsometry.coe_toLinearMap, map_sub, LinearIsometry.coe_toLinearMap]
      rfl
    rw [hsub, heq]
    have hle : ν.toContinuousMapDual φ ≤ ‖ν‖ := by
      calc ν.toContinuousMapDual φ
        _ ≤ ‖ν.toContinuousMapDual φ‖ := le_abs_self _
        _ ≤ ‖ν.toContinuousMapDual‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖ν‖ * ‖φ‖ := by rw [LinearIsometry.norm_map]
        _ ≤ ‖ν‖ * 1 := mul_le_mul_of_nonneg_left hφ (norm_nonneg ν)
        _ = ‖ν‖ := mul_one _
    linarith
  · intro hsub
    have h0 := hsub 0
    have h2 := hsub ((2 : ℝ) • μ)
    have heq : μ.toContinuousMapDual φ = ‖μ‖ := by
      have h0' : ‖μ‖ + (-μ).toContinuousMapDual φ ≤ 0 := by
        simpa [B, norm_zero] using h0
      have hneg_map : (-μ).toContinuousMapDual φ = -(μ.toContinuousMapDual φ) := by
        rw [← LinearIsometry.coe_toLinearMap, map_neg, LinearIsometry.coe_toLinearMap]
        rfl
      have h2' : ‖μ‖ + ((2 : ℝ) • μ - μ).toContinuousMapDual φ ≤ ‖(2 : ℝ) • μ‖ := h2
      have h2s : (2 : ℝ) • μ - μ = μ := by module
      have h2n : ‖(2 : ℝ) • μ‖ = 2 * ‖μ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [h2s, h2n] at h2'
      linarith
    refine ⟨?_, heq⟩
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    have hpos := hsub (μ + RadonSignedMeasure.dirac x)
    have hneg := hsub (μ - RadonSignedMeasure.dirac x)
    have h1 : φ x ≤ 1 := by
      have htri : ‖μ + RadonSignedMeasure.dirac x‖ ≤ ‖μ‖ + 1 :=
        (norm_add_le _ _).trans (by rw [RadonSignedMeasure.norm_dirac])
      have hdiff : (μ + RadonSignedMeasure.dirac x) - μ = RadonSignedMeasure.dirac x := by abel
      have hp' : ‖μ‖ + φ x ≤ ‖μ + RadonSignedMeasure.dirac x‖ := by
        simpa [B, hdiff, RadonSignedMeasure.toContinuousMapDual_dirac] using hpos
      linarith
    have h2 : -φ x ≤ 1 := by
      have htri : ‖μ - RadonSignedMeasure.dirac x‖ ≤ ‖μ‖ + 1 :=
        (norm_sub_le _ _).trans (by rw [RadonSignedMeasure.norm_dirac])
      have hdiff : (μ - RadonSignedMeasure.dirac x) - μ = -RadonSignedMeasure.dirac x := by abel
      have hmap : (-RadonSignedMeasure.dirac x).toContinuousMapDual φ = -φ x := by
        rw [← LinearIsometry.coe_toLinearMap, map_neg, LinearIsometry.coe_toLinearMap]
        change -(RadonSignedMeasure.dirac x).toContinuousMapDual φ = -φ x
        rw [RadonSignedMeasure.toContinuousMapDual_dirac]
      have hn' : ‖μ‖ + (-RadonSignedMeasure.dirac x).toContinuousMapDual φ ≤
          ‖μ - RadonSignedMeasure.dirac x‖ := by
        simpa [B, hdiff] using hneg
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩

/-- If `φ ∈ ∂‖μ‖_TV`, then `φ = 1` on the support of `μ⁺`. -/
theorem apply_eq_one_of_mem_support_posPart {μ : RadonSignedMeasure K} {φ : C(K, ℝ)}
    (hφ : φ ∈ tvSubdiff μ) {x : K}
    (hx : x ∈ μ.toSignedMeasure.toJordanDecomposition.posPart.support) :
    φ x = 1 := by
  let μp := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μn := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hφ_le : ∀ y, |φ y| ≤ 1 := fun y ↦ by
    have := ContinuousMap.norm_coe_le_norm φ y
    rw [Real.norm_eq_abs] at this
    exact this.trans hφ.1
  have hnorm_eq : ‖μ‖ = μp.real Set.univ + μn.real Set.univ := by
    rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def,
      totalVariation_eq_add_parts, measureReal_add_apply]
  have hint_pos : Integrable (fun y ↦ 1 - φ y) μp :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hint_neg : Integrable (fun y ↦ 1 + φ y) μn :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hsum_zero : (∫ y, (1 - φ y) ∂μp) + (∫ y, (1 + φ y) ∂μn) = 0 := by
    have h1 : ∫ y, (1 - φ y) ∂μp = μp.real Set.univ - ∫ y, φ y ∂μp := by
      rw [integral_sub (integrable_const 1)
        (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      simp
    have h2 : ∫ y, (1 + φ y) ∂μn = μn.real Set.univ + ∫ y, φ y ∂μn := by
      rw [integral_add (integrable_const 1)
        (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      simp
    have h3 : (∫ y, φ y ∂μp) - (∫ y, φ y ∂μn) = ‖μ‖ := by
      rw [← RadonSignedMeasure.toContinuousMapDual_apply]; exact hφ.2
    linarith
  have hnn1 : 0 ≤ ∫ y, (1 - φ y) ∂μp :=
    integral_nonneg fun y ↦ sub_nonneg.mpr (abs_le.mp (hφ_le y)).2
  have hnn2 : 0 ≤ ∫ y, (1 + φ y) ∂μn :=
    integral_nonneg fun y ↦ show (0 : ℝ) ≤ 1 + φ y by linarith [(abs_le.mp (hφ_le y)).1]
  have hp0 : ∫ y, (1 - φ y) ∂μp = 0 := by linarith
  by_contra hne
  have hlt : φ x < 1 := lt_of_le_of_ne (abs_le.mp (hφ_le x)).2 hne
  let δ : ℝ := (1 - φ x) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
  have hU_open : IsOpen {y : K | δ < 1 - φ y} :=
    isOpen_lt continuous_const (continuous_const.sub φ.continuous)
  have hxU : x ∈ {y : K | δ < 1 - φ y} := by
    change (1 - φ x) / 2 < 1 - φ x
    linarith
  have hμU_pos : 0 < μp {y : K | δ < 1 - φ y} :=
    (Measure.mem_support_iff_forall x).mp hx _ (hU_open.mem_nhds hxU)
  have hμU_real : 0 < μp.real {y : K | δ < 1 - φ y} :=
    ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μp _)
  have hlow : δ * μp.real {y : K | δ < 1 - φ y} ≤ ∫ y, (1 - φ y) ∂μp := by
    calc δ * μp.real {y : K | δ < 1 - φ y}
      _ = ∫ y, ({y : K | δ < 1 - φ y}).indicator (fun _ ↦ δ) y ∂μp := by
          rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y, (1 - φ y) ∂μp := by
          refine integral_mono ((integrable_const δ).indicator hU_open.measurableSet) hint_pos
            fun y ↦ ?_
          by_cases hy : y ∈ {y : K | δ < 1 - φ y}
          · rw [Set.indicator_of_mem hy]; exact le_of_lt hy
          · rw [Set.indicator_of_notMem hy]; exact sub_nonneg.mpr (abs_le.mp (hφ_le y)).2
  have : 0 < δ * μp.real {y : K | δ < 1 - φ y} := mul_pos hδ hμU_real
  linarith

/-- If `φ ∈ ∂‖μ‖_TV`, then `φ = -1` on the support of `μ⁻`. -/
theorem apply_eq_neg_one_of_mem_support_negPart {μ : RadonSignedMeasure K} {φ : C(K, ℝ)}
    (hφ : φ ∈ tvSubdiff μ) {x : K}
    (hx : x ∈ μ.toSignedMeasure.toJordanDecomposition.negPart.support) :
    φ x = -1 := by
  have hneg : -φ ∈ tvSubdiff (-μ) := by
    rw [mem_tvSubdiff_iff] at hφ ⊢
    refine ⟨by simpa using hφ.1, ?_⟩
    have hmap : (-μ).toContinuousMapDual = -μ.toContinuousMapDual := map_neg _ μ
    rw [norm_neg, hmap, neg_apply, map_neg, neg_neg, hφ.2]
  have hjd : (-μ).toSignedMeasure.toJordanDecomposition.posPart =
      μ.toSignedMeasure.toJordanDecomposition.negPart := by
    rw [RadonSignedMeasure.toSignedMeasure_neg, SignedMeasure.toJordanDecomposition_neg]
    rfl
  have h := apply_eq_one_of_mem_support_posPart hneg (hjd ▸ hx)
  change -φ x = 1 at h
  linarith

/-- If `φ ∈ ∂‖μ‖_TV`, then `radonSupport μ ⊆ {x ∈ K | |φ x| = 1}`. -/
theorem radonSupport_subset_of_mem_tvSubdiff {μ : RadonSignedMeasure K} {φ : C(K, ℝ)}
    (hφ : φ ∈ tvSubdiff μ) :
    radonSupport μ ⊆ {x : K | |φ x| = 1} := by
  intro x hx
  rw [radonSupport_def, totalVariation_eq_add_parts, Measure.support_add] at hx
  rcases hx with hxp | hxn
  · rw [Set.mem_ofPred_eq, apply_eq_one_of_mem_support_posPart hφ hxp, abs_one]
  · rw [Set.mem_ofPred_eq, apply_eq_neg_one_of_mem_support_negPart hφ hxn, abs_neg, abs_one]

/-- Sign complementarity for point masses: if `φ ∈ ∂‖μ‖_TV` and `μ {x} ≠ 0`, then `φ x = 1` when
`0 < μ {x}` and `φ x = -1` when `μ {x} < 0`. -/
theorem apply_eq_sign_of_singleton_ne_zero {μ : RadonSignedMeasure K} {φ : C(K, ℝ)}
    (hφ : φ ∈ tvSubdiff μ) {x : K} :
    (0 < μ {x} → φ x = 1) ∧ (μ {x} < 0 → φ x = -1) := by
  have hsplit := signedMeasure_apply_eq_sub_parts μ (measurableSet_singleton x)
  constructor
  · intro hpos
    have hnn :=
      measureReal_nonneg (μ := μ.toSignedMeasure.toJordanDecomposition.negPart) (s := {x})
    have h1 : 0 < μ.toSignedMeasure.toJordanDecomposition.posPart.real {x} := by linarith
    have h2 : 0 < μ.toSignedMeasure.toJordanDecomposition.posPart {x} := by
      by_contra h0; push Not at h0
      have h0' := nonpos_iff_eq_zero.mp h0
      simp [measureReal_def, h0'] at h1
    have hsupp : x ∈ μ.toSignedMeasure.toJordanDecomposition.posPart.support := by
      rw [Measure.mem_support_iff_forall]
      intro U hU
      exact h2.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    exact apply_eq_one_of_mem_support_posPart hφ hsupp
  · intro hneg
    have hnn :=
      measureReal_nonneg (μ := μ.toSignedMeasure.toJordanDecomposition.posPart) (s := {x})
    have h1 : 0 < μ.toSignedMeasure.toJordanDecomposition.negPart.real {x} := by linarith
    have h2 : 0 < μ.toSignedMeasure.toJordanDecomposition.negPart {x} := by
      by_contra h0; push Not at h0
      have h0' := nonpos_iff_eq_zero.mp h0
      simp [measureReal_def, h0'] at h1
    have hsupp : x ∈ μ.toSignedMeasure.toJordanDecomposition.negPart.support := by
      rw [Measure.mem_support_iff_forall]
      intro U hU
      exact h2.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    exact apply_eq_neg_one_of_mem_support_negPart hφ hsupp

end RadonSupport

end Papers.arxiv_2603_17785
